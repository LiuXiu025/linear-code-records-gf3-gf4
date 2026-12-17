using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Numerics;
using System.Text;
using System.Threading;
using System.Threading.Tasks;

namespace CodeHunter
{
    public sealed class GFField
    {
        public readonly int Q;
        public readonly int P;
        public readonly int M;
        public readonly byte[] Add;
        public readonly byte[] Sub;
        public readonly byte[] Mul;
        public readonly byte[] Neg;
        public readonly byte[] Inv;

        public GFField(int q)
        {
            Q = q;
            int[] poly;
            switch (q)
            {
                case 2: P = 2; M = 1; poly = new int[] { 0, 1 }; break;
                case 3: P = 3; M = 1; poly = new int[] { 0, 1 }; break;
                case 4: P = 2; M = 2; poly = new int[] { 1, 1, 1 }; break;
                case 5: P = 5; M = 1; poly = new int[] { 0, 1 }; break;
                case 7: P = 7; M = 1; poly = new int[] { 0, 1 }; break;
                case 8: P = 2; M = 3; poly = new int[] { 1, 1, 0, 1 }; break;
                case 9: P = 3; M = 2; poly = new int[] { 2, 2, 1 }; break;
                default: throw new ArgumentException("Unsupported GF(q): " + q);
            }
            Add = new byte[q * q];
            Sub = new byte[q * q];
            Mul = new byte[q * q];
            Neg = new byte[q];
            Inv = new byte[q];

            for (int a = 0; a < q; a++)
            {
                int[] da = Decode(a);
                int[] nda = new int[M];
                for (int i = 0; i < M; i++) nda[i] = (P - (da[i] % P)) % P;
                Neg[a] = (byte)Encode(nda);

                for (int b = 0; b < q; b++)
                {
                    int[] db = Decode(b);
                    int[] sa = new int[M];
                    int[] sb = new int[M];
                    for (int i = 0; i < M; i++)
                    {
                        sa[i] = (da[i] + db[i]) % P;
                        sb[i] = (da[i] - db[i] + P) % P;
                    }
                    Add[a * q + b] = (byte)Encode(sa);
                    Sub[a * q + b] = (byte)Encode(sb);

                    if (M == 1)
                    {
                        Mul[a * q + b] = (byte)((a * b) % P);
                    }
                    else
                    {
                        int[] prod = new int[2 * M - 1];
                        for (int i = 0; i < M; i++)
                            for (int j = 0; j < M; j++)
                                prod[i + j] = (prod[i + j] + da[i] * db[j]) % P;
                        for (int deg = 2 * M - 2; deg >= M; deg--)
                        {
                            int coef = prod[deg];
                            if (coef != 0)
                            {
                                for (int j = 0; j <= M; j++)
                                    prod[deg - M + j] = (prod[deg - M + j] - coef * poly[j] + P * P) % P;
                            }
                        }
                        Mul[a * q + b] = (byte)Encode(prod);
                    }
                }
            }
            for (int a = 1; a < q; a++)
            {
                for (int b = 1; b < q; b++)
                {
                    if (Mul[a * q + b] == 1) { Inv[a] = (byte)b; break; }
                }
            }
        }

        private int[] Decode(int a)
        {
            int[] d = new int[M];
            int v = a;
            for (int i = 0; i < M; i++) { d[i] = v % P; v /= P; }
            return d;
        }

        private int Encode(int[] d)
        {
            int v = 0, mul = 1;
            for (int i = 0; i < M; i++) { v += ((d[i] % P + P) % P) * mul; mul *= P; }
            return v;
        }

        public byte Pow(byte a, int exp)
        {
            byte res = 1;
            byte cur = a;
            int e = exp;
            while (e > 0)
            {
                if ((e & 1) != 0) res = Mul[res * Q + cur];
                cur = Mul[cur * Q + cur];
                e >>= 1;
            }
            return res;
        }

        public int Rank(byte[] G, int k, int n)
        {
            byte[] mat = new byte[k * n];
            Buffer.BlockCopy(G, 0, mat, 0, k * n);
            int r = 0;
            for (int c = 0; c < n && r < k; c++)
            {
                int piv = -1;
                for (int i = r; i < k; i++)
                {
                    if (mat[i * n + c] != 0) { piv = i; break; }
                }
                if (piv < 0) continue;
                if (piv != r)
                {
                    for (int j = c; j < n; j++)
                    {
                        byte tmp = mat[r * n + j];
                        mat[r * n + j] = mat[piv * n + j];
                        mat[piv * n + j] = tmp;
                    }
                }
                byte pivInv = Inv[mat[r * n + c]];
                for (int j = c; j < n; j++)
                    mat[r * n + j] = Mul[mat[r * n + j] * Q + pivInv];
                for (int i = 0; i < k; i++)
                {
                    if (i != r && mat[i * n + c] != 0)
                    {
                        byte fac = mat[i * n + c];
                        for (int j = c; j < n; j++)
                        {
                            byte p = Mul[fac * Q + mat[r * n + j]];
                            mat[i * n + j] = Sub[mat[i * n + j] * Q + p];
                        }
                    }
                }
                r++;
            }
            return r;
        }
    }

    public sealed class IrredFactor
    {
        public byte[] Poly;
        public int Mult;
    }

    public sealed class FactorCacheEntry
    {
        public int M;
        public byte Lam;
        public byte[] XmMinusLam;
        public List<IrredFactor> Factors;
        public bool[] CanMakeDeg;
    }

    public sealed class PolyGF
    {
        private readonly GFField F;
        private readonly int Q;

        public PolyGF(GFField f)
        {
            F = f;
            Q = f.Q;
        }

        public static byte[] Trim(byte[] a)
        {
            int len = a.Length;
            while (len > 0 && a[len - 1] == 0) len--;
            if (len == a.Length) return a;
            byte[] r = new byte[len];
            if (len > 0) Buffer.BlockCopy(a, 0, r, 0, len);
            return r;
        }

        public static int Deg(byte[] a)
        {
            return a.Length - 1;
        }

        public static bool Equal(byte[] a, byte[] b)
        {
            if (a.Length != b.Length) return false;
            for (int i = 0; i < a.Length; i++) if (a[i] != b[i]) return false;
            return true;
        }

        public byte[] Add(byte[] a, byte[] b)
        {
            int n = Math.Max(a.Length, b.Length);
            byte[] r = new byte[n];
            for (int i = 0; i < n; i++)
            {
                byte va = (i < a.Length) ? a[i] : (byte)0;
                byte vb = (i < b.Length) ? b[i] : (byte)0;
                r[i] = F.Add[va * Q + vb];
            }
            return Trim(r);
        }

        public byte[] Sub(byte[] a, byte[] b)
        {
            int n = Math.Max(a.Length, b.Length);
            byte[] r = new byte[n];
            for (int i = 0; i < n; i++)
            {
                byte va = (i < a.Length) ? a[i] : (byte)0;
                byte vb = (i < b.Length) ? b[i] : (byte)0;
                r[i] = F.Sub[va * Q + vb];
            }
            return Trim(r);
        }

        public byte[] Mul(byte[] a, byte[] b)
        {
            if (a.Length == 0 || b.Length == 0) return new byte[0];
            byte[] r = new byte[a.Length + b.Length - 1];
            for (int i = 0; i < a.Length; i++)
            {
                byte ai = a[i];
                if (ai == 0) continue;
                for (int j = 0; j < b.Length; j++)
                {
                    byte bj = b[j];
                    if (bj == 0) continue;
                    r[i + j] = F.Add[r[i + j] * Q + F.Mul[ai * Q + bj]];
                }
            }
            return Trim(r);
        }

        public byte[] DivMod(byte[] a, byte[] b, out byte[] rem)
        {
            if (b.Length == 0) throw new DivideByZeroException();
            byte[] r = (byte[])a.Clone();
            int db = b.Length - 1;
            if (a.Length - 1 < db) { rem = Trim(r); return new byte[0]; }
            byte invB = F.Inv[b[db]];
            byte[] quo = new byte[a.Length - db];
            for (int i = a.Length - 1; i >= db; i--)
            {
                byte coef = r[i];
                if (coef == 0) continue;
                byte fac = F.Mul[coef * Q + invB];
                quo[i - db] = fac;
                for (int j = 0; j <= db; j++)
                    r[i - db + j] = F.Sub[r[i - db + j] * Q + F.Mul[fac * Q + b[j]]];
            }
            rem = Trim(r);
            return Trim(quo);
        }

        public byte[] Mod(byte[] a, byte[] m)
        {
            byte[] rem;
            DivMod(a, m, out rem);
            return rem;
        }

        public byte[] MakeMonic(byte[] a)
        {
            byte[] t = Trim(a);
            if (t.Length == 0) return t;
            byte invL = F.Inv[t[t.Length - 1]];
            if (invL == 1) return t;
            byte[] r = new byte[t.Length];
            for (int i = 0; i < t.Length; i++) r[i] = F.Mul[t[i] * Q + invL];
            return r;
        }

        public byte[] Gcd(byte[] a, byte[] b)
        {
            byte[] x = Trim(a);
            byte[] y = Trim(b);
            while (y.Length > 0)
            {
                byte[] rem;
                DivMod(x, y, out rem);
                x = y;
                y = rem;
            }
            return MakeMonic(x);
        }

        public byte[] MulMod(byte[] a, byte[] b, byte[] m)
        {
            return Mod(Mul(a, b), m);
        }

        public byte[] PowMod(byte[] a, long exp, byte[] m)
        {
            byte[] res = new byte[] { 1 };
            byte[] cur = Mod(a, m);
            long e = exp;
            while (e > 0)
            {
                if ((e & 1L) != 0) res = MulMod(res, cur, m);
                cur = MulMod(cur, cur, m);
                e >>= 1;
            }
            return res;
        }

        public byte[] PowModBig(byte[] a, BigInteger exp, byte[] m)
        {
            byte[] res = new byte[] { 1 };
            byte[] cur = Mod(a, m);
            BigInteger e = exp;
            while (e > BigInteger.Zero)
            {
                if (!e.IsEven) res = MulMod(res, cur, m);
                cur = MulMod(cur, cur, m);
                e >>= 1;
            }
            return res;
        }

        public List<IrredFactor> FactorXmMinusLam(int m, byte lam, Random rng)
        {
            int p = F.P;
            int e = 0;
            int mSqf = m;
            while (mSqf % p == 0) { mSqf /= p; e++; }
            int mult = 1;
            for (int i = 0; i < e; i++) mult *= p;

            byte lamRoot = lam;
            int frobInvExp = Q / p;
            for (int i = 0; i < e; i++) lamRoot = F.Pow(lamRoot, frobInvExp);

            byte[] F0 = new byte[mSqf + 1];
            F0[mSqf] = 1;
            F0[0] = F.Neg[lamRoot];
            F0 = Trim(F0);

            byte[] polyX = new byte[] { 0, 1 };
            byte[] polyOne = new byte[] { 1 };
            List<IrredFactor> factors = new List<IrredFactor>();

            byte[] curF = F0;
            byte[] Xpow = new byte[] { 0, 1 };

            for (int d = 1; Deg(curF) >= 2 * d; d++)
            {
                Xpow = PowMod(Xpow, (long)Q, curF);
                byte[] gd = Gcd(curF, Sub(Xpow, polyX));
                if (Deg(gd) > 0)
                {
                    byte[] rem;
                    curF = DivMod(curF, gd, out rem);
                    List<byte[]> irreds = SplitEqualDegree(gd, d, polyOne, rng);
                    for (int i = 0; i < irreds.Count; i++)
                        factors.Add(new IrredFactor { Poly = irreds[i], Mult = mult });
                }
            }
            if (Deg(curF) > 0)
            {
                factors.Add(new IrredFactor { Poly = MakeMonic(curF), Mult = mult });
            }
            return factors;
        }

        private List<byte[]> SplitEqualDegree(byte[] gd, int d, byte[] polyOne, Random rng)
        {
            List<byte[]> result = new List<byte[]>();
            Queue<byte[]> queue = new Queue<byte[]>();
            queue.Enqueue(MakeMonic(gd));

            bool isChar2 = (F.P == 2);
            BigInteger oddExp = BigInteger.Zero;
            if (!isChar2)
                oddExp = (BigInteger.Pow(Q, d) - BigInteger.One) >> 1;
            int traceSteps = F.M * d;

            while (queue.Count > 0)
            {
                byte[] f = queue.Dequeue();
                int df = Deg(f);
                if (df == d) { result.Add(f); continue; }

                while (true)
                {
                    byte[] rPoly = new byte[df];
                    for (int i = 0; i < df; i++) rPoly[i] = (byte)rng.Next(Q);
                    rPoly = Trim(rPoly);
                    if (Deg(rPoly) < 1) continue;

                    byte[] g = Gcd(f, rPoly);
                    if (Deg(g) > 0 && Deg(g) < df)
                    {
                        byte[] rem;
                        byte[] q2 = DivMod(f, g, out rem);
                        queue.Enqueue(MakeMonic(g));
                        queue.Enqueue(MakeMonic(q2));
                        break;
                    }

                    byte[] sPoly;
                    if (!isChar2)
                    {
                        sPoly = Sub(PowModBig(rPoly, oddExp, f), polyOne);
                    }
                    else
                    {
                        sPoly = new byte[0];
                        byte[] cur = rPoly;
                        for (int st = 0; st < traceSteps; st++)
                        {
                            sPoly = Add(sPoly, cur);
                            cur = MulMod(cur, cur, f);
                        }
                    }

                    byte[] g2 = Gcd(f, sPoly);
                    if (Deg(g2) > 0 && Deg(g2) < df)
                    {
                        byte[] rem;
                        byte[] q2 = DivMod(f, g2, out rem);
                        queue.Enqueue(MakeMonic(g2));
                        queue.Enqueue(MakeMonic(q2));
                        break;
                    }
                }
            }
            return result;
        }

        public FactorCacheEntry BuildFactorEntry(int m, byte lam, int maxDegH, Random rng)
        {
            List<IrredFactor> facs = FactorXmMinusLam(m, lam, rng);
            byte[] xmMinusLam = new byte[m + 1];
            xmMinusLam[m] = 1;
            xmMinusLam[0] = F.Neg[lam];
            bool[] dp = new bool[maxDegH + 1];
            dp[0] = true;
            for (int i = 0; i < facs.Count; i++)
            {
                int df = Deg(facs[i].Poly);
                int mult = facs[i].Mult;
                for (int d = maxDegH; d >= 0; d--)
                {
                    if (!dp[d]) continue;
                    for (int c = 1; c <= mult && d + c * df <= maxDegH; c++)
                        dp[d + c * df] = true;
                }
            }
            return new FactorCacheEntry
            {
                M = m,
                Lam = lam,
                XmMinusLam = xmMinusLam,
                Factors = facs,
                CanMakeDeg = dp,
            };
        }

        public ConstaDivisor SampleDivisorOfDeg(FactorCacheEntry entry, int targetDeg, Random rng)
        {
            return SampleDivisorAvoidingRoot(entry, targetDeg, 0, rng);
        }

        public ConstaDivisor SampleDivisorAvoidingRoot(FactorCacheEntry entry, int targetDeg, byte forbiddenRoot, Random rng)
        {
            if (targetDeg < 1 || targetDeg > entry.M || targetDeg >= entry.CanMakeDeg.Length || !entry.CanMakeDeg[targetDeg])
                return null;

            List<IrredFactor> allFacs = entry.Factors;
            List<IrredFactor> facs = new List<IrredFactor>(allFacs.Count);
            byte negRoot = (forbiddenRoot != 0) ? F.Neg[forbiddenRoot] : (byte)0;
            for (int i = 0; i < allFacs.Count; i++)
            {
                IrredFactor fc = allFacs[i];
                if (forbiddenRoot != 0 && fc.Poly.Length == 2 && fc.Poly[1] == 1 && fc.Poly[0] == negRoot)
                    continue;
                facs.Add(fc);
            }
            if (facs.Count == 0) return null;

            int nFac = facs.Count;
            int[] order = new int[nFac];
            for (int i = 0; i < nFac; i++) order[i] = i;
            for (int i = nFac - 1; i > 0; i--)
            {
                int j = rng.Next(i + 1);
                int t = order[i]; order[i] = order[j]; order[j] = t;
            }

            bool[,] reach = new bool[nFac + 1, targetDeg + 1];
            reach[nFac, 0] = true;
            for (int idx = nFac - 1; idx >= 0; idx--)
            {
                IrredFactor fc = facs[order[idx]];
                int df = Deg(fc.Poly);
                for (int rem = 0; rem <= targetDeg; rem++)
                {
                    for (int c = 0; c <= fc.Mult && c * df <= rem; c++)
                    {
                        if (reach[idx + 1, rem - c * df]) { reach[idx, rem] = true; break; }
                    }
                }
            }
            if (!reach[0, targetDeg]) return null;

            byte[] h = new byte[] { 1 };
            int curRem = targetDeg;
            for (int idx = 0; idx < nFac; idx++)
            {
                IrredFactor fc = facs[order[idx]];
                int df = Deg(fc.Poly);
                List<int> validC = new List<int>();
                for (int c = 0; c <= fc.Mult && c * df <= curRem; c++)
                {
                    if (reach[idx + 1, curRem - c * df]) validC.Add(c);
                }
                int chosenC = validC[rng.Next(validC.Count)];
                for (int c = 0; c < chosenC; c++) h = Mul(h, fc.Poly);
                curRem -= chosenC * df;
            }
            byte[] remPoly;
            byte[] g = DivMod(entry.XmMinusLam, h, out remPoly);
            if (remPoly.Length != 0) return null;
            return new ConstaDivisor { M = entry.M, Lam = entry.Lam, DegH = targetDeg, H = h, G = g };
        }

        public ConstaDivisor SampleJointWithRoot(FactorCacheEntry entry, int k, byte zeta, Random rng)
        {
            if (k < 2 || k > entry.M) return null;
            byte[] linRoot = new byte[] { F.Neg[zeta], 1 };
            List<IrredFactor> remFacs = new List<IrredFactor>(entry.Factors.Count);
            bool foundRoot = false;
            for (int i = 0; i < entry.Factors.Count; i++)
            {
                IrredFactor fc = entry.Factors[i];
                if (!foundRoot && Equal(fc.Poly, linRoot))
                {
                    foundRoot = true;
                    if (fc.Mult > 1)
                        remFacs.Add(new IrredFactor { Poly = fc.Poly, Mult = fc.Mult - 1 });
                }
                else
                {
                    remFacs.Add(fc);
                }
            }
            if (!foundRoot || remFacs.Count == 0) return null;

            int kSub = k - 1;
            int nFac = remFacs.Count;

            // Bias 45% toward a single irreducible factor of degree kSub or product of two equal-degree factors if available
            byte[] hSub = null;
            if (rng.Next(100) < 45)
            {
                List<byte[]> irredsKSub = new List<byte[]>();
                Dictionary<int, List<IrredFactor>> byDeg = new Dictionary<int, List<IrredFactor>>();
                for (int i = 0; i < nFac; i++)
                {
                    IrredFactor fc = remFacs[i];
                    int df = Deg(fc.Poly);
                    if (df == kSub) irredsKSub.Add(fc.Poly);
                    List<IrredFactor> lst;
                    if (!byDeg.TryGetValue(df, out lst)) { lst = new List<IrredFactor>(); byDeg[df] = lst; }
                    lst.Add(fc);
                }
                if (irredsKSub.Count > 0 && rng.Next(100) < 65)
                {
                    hSub = irredsKSub[rng.Next(irredsKSub.Count)];
                }
                else if (kSub % 2 == 0)
                {
                    int half = kSub / 2;
                    List<IrredFactor> halves;
                    if (byDeg.TryGetValue(half, out halves) && halves.Count >= 2)
                    {
                        int a = rng.Next(halves.Count);
                        int b = rng.Next(halves.Count);
                        if (a != b || halves[a].Mult >= 2) hSub = Mul(halves[a].Poly, halves[b].Poly);
                    }
                }
            }

            if (hSub == null)
            {
                int[] order = new int[nFac];
                for (int i = 0; i < nFac; i++) order[i] = i;
                for (int i = nFac - 1; i > 0; i--)
                {
                    int j = rng.Next(i + 1);
                    int t = order[i]; order[i] = order[j]; order[j] = t;
                }
                bool[,] reach = new bool[nFac + 1, kSub + 1];
                reach[nFac, 0] = true;
                for (int idx = nFac - 1; idx >= 0; idx--)
                {
                    IrredFactor fc = remFacs[order[idx]];
                    int df = Deg(fc.Poly);
                    for (int rem = 0; rem <= kSub; rem++)
                    {
                        for (int c = 0; c <= fc.Mult && c * df <= rem; c++)
                        {
                            if (reach[idx + 1, rem - c * df]) { reach[idx, rem] = true; break; }
                        }
                    }
                }
                if (!reach[0, kSub]) return null;

                hSub = new byte[] { 1 };
                int curRem = kSub;
                for (int idx = 0; idx < nFac; idx++)
                {
                    IrredFactor fc = remFacs[order[idx]];
                    int df = Deg(fc.Poly);
                    List<int> validC = new List<int>();
                    for (int c = 0; c <= fc.Mult && c * df <= curRem; c++)
                    {
                        if (reach[idx + 1, curRem - c * df]) validC.Add(c);
                    }
                    int chosenC = validC[rng.Next(validC.Count)];
                    for (int c = 0; c < chosenC; c++) hSub = Mul(hSub, fc.Poly);
                    curRem -= chosenC * df;
                }
            }

            byte[] hFull = Mul(linRoot, hSub);
            byte[] remPoly;
            byte[] g = DivMod(entry.XmMinusLam, hFull, out remPoly);
            if (remPoly.Length != 0) return null;
            return new ConstaDivisor { M = entry.M, Lam = entry.Lam, DegH = k, H = hFull, G = g };
        }

        public ConstaDivisor SampleJointWithTwoRoots(FactorCacheEntry entry, int k, byte z1, byte z2, Random rng)
        {
            if (k < 3 || k > entry.M || z1 == z2) return null;
            byte[] lin1 = new byte[] { F.Neg[z1], 1 };
            byte[] lin2 = new byte[] { F.Neg[z2], 1 };
            List<IrredFactor> remFacs = new List<IrredFactor>(entry.Factors.Count);
            bool found1 = false, found2 = false;
            for (int i = 0; i < entry.Factors.Count; i++)
            {
                IrredFactor fc = entry.Factors[i];
                int usedMult = fc.Mult;
                if (!found1 && Equal(fc.Poly, lin1)) { found1 = true; usedMult--; }
                if (!found2 && Equal(fc.Poly, lin2) && usedMult > 0) { found2 = true; usedMult--; }
                if (usedMult > 0)
                    remFacs.Add(new IrredFactor { Poly = fc.Poly, Mult = usedMult });
            }
            if (!found1 || !found2 || remFacs.Count == 0) return null;

            int kSub2 = k - 2;
            int nFac = remFacs.Count;
            int[] order = new int[nFac];
            for (int i = 0; i < nFac; i++) order[i] = i;
            for (int i = nFac - 1; i > 0; i--)
            {
                int j = rng.Next(i + 1);
                int t = order[i]; order[i] = order[j]; order[j] = t;
            }
            bool[,] reach = new bool[nFac + 1, kSub2 + 1];
            reach[nFac, 0] = true;
            for (int idx = nFac - 1; idx >= 0; idx--)
            {
                IrredFactor fc = remFacs[order[idx]];
                int df = Deg(fc.Poly);
                for (int rem = 0; rem <= kSub2; rem++)
                {
                    for (int c = 0; c <= fc.Mult && c * df <= rem; c++)
                    {
                        if (reach[idx + 1, rem - c * df]) { reach[idx, rem] = true; break; }
                    }
                }
            }
            if (!reach[0, kSub2]) return null;

            byte[] hSub2 = new byte[] { 1 };
            int curRem = kSub2;
            for (int idx = 0; idx < nFac; idx++)
            {
                IrredFactor fc = remFacs[order[idx]];
                int df = Deg(fc.Poly);
                List<int> validC = new List<int>();
                for (int c = 0; c <= fc.Mult && c * df <= curRem; c++)
                {
                    if (reach[idx + 1, curRem - c * df]) validC.Add(c);
                }
                int chosenC = validC[rng.Next(validC.Count)];
                for (int c = 0; c < chosenC; c++) hSub2 = Mul(hSub2, fc.Poly);
                curRem -= chosenC * df;
            }

            byte[] hFull = Mul(Mul(lin1, lin2), hSub2);
            byte[] remPoly;
            byte[] g = DivMod(entry.XmMinusLam, hFull, out remPoly);
            if (remPoly.Length != 0) return null;
            return new ConstaDivisor { M = entry.M, Lam = entry.Lam, DegH = k, H = hFull, G = g };
        }

        public ConstaDivisor SampleJointWithDeg2Divisor(FactorCacheEntry entry, int k, Random rng, out byte[] h2Out)
        {
            h2Out = null;
            if (k < 3 || k > entry.M) return null;

            List<IrredFactor> quadIrreds = new List<IrredFactor>();
            List<IrredFactor> linFacs = new List<IrredFactor>();
            for (int i = 0; i < entry.Factors.Count; i++)
            {
                IrredFactor fc = entry.Factors[i];
                int df = Deg(fc.Poly);
                if (df == 2) quadIrreds.Add(fc);
                else if (df == 1) linFacs.Add(fc);
            }

            List<byte[]> h2Cands = new List<byte[]>();
            List<int> h2Kind = new List<int>(); // 1=irred deg2, 2=lin pair same, 3=lin pair distinct
            List<int> h2IdxA = new List<int>();
            List<int> h2IdxB = new List<int>();

            bool preferIrred = (quadIrreds.Count > 0) && (linFacs.Count < 2 || rng.Next(100) < 85);
            if (preferIrred)
            {
                int pick = rng.Next(quadIrreds.Count);
                IrredFactor qf = quadIrreds[pick];
                byte[] h2 = MakeMonic(qf.Poly);
                List<IrredFactor> remFacs = new List<IrredFactor>(entry.Factors.Count);
                for (int i = 0; i < entry.Factors.Count; i++)
                {
                    IrredFactor fc = entry.Factors[i];
                    if (Equal(fc.Poly, qf.Poly))
                    {
                        if (fc.Mult > 1) remFacs.Add(new IrredFactor { Poly = fc.Poly, Mult = fc.Mult - 1 });
                    }
                    else remFacs.Add(fc);
                }
                ConstaDivisor res = FinishDeg2Sample(entry, k, h2, remFacs, rng);
                if (res != null) { h2Out = h2; return res; }
            }

            // Fallback: any quadratic irreducible or any pair of linear factors
            for (int i = 0; i < quadIrreds.Count; i++)
            {
                byte[] h2 = MakeMonic(quadIrreds[i].Poly);
                List<IrredFactor> remFacs = new List<IrredFactor>(entry.Factors.Count);
                for (int j = 0; j < entry.Factors.Count; j++)
                {
                    IrredFactor fc = entry.Factors[j];
                    if (Equal(fc.Poly, quadIrreds[i].Poly))
                    {
                        if (fc.Mult > 1) remFacs.Add(new IrredFactor { Poly = fc.Poly, Mult = fc.Mult - 1 });
                    }
                    else remFacs.Add(fc);
                }
                ConstaDivisor res = FinishDeg2Sample(entry, k, h2, remFacs, rng);
                if (res != null) { h2Out = h2; return res; }
            }

            if (linFacs.Count > 0)
            {
                for (int tries = 0; tries < 6; tries++)
                {
                    int i1 = rng.Next(linFacs.Count);
                    int i2 = rng.Next(linFacs.Count);
                    if (i1 == i2 && linFacs[i1].Mult < 2) continue;
                    byte[] h2 = MakeMonic(Mul(linFacs[i1].Poly, linFacs[i2].Poly));
                    List<IrredFactor> remFacs = new List<IrredFactor>(entry.Factors.Count);
                    for (int j = 0; j < entry.Factors.Count; j++)
                    {
                        IrredFactor fc = entry.Factors[j];
                        int mLeft = fc.Mult;
                        if (Equal(fc.Poly, linFacs[i1].Poly)) mLeft--;
                        if (Equal(fc.Poly, linFacs[i2].Poly) && mLeft > 0) mLeft--;
                        if (mLeft > 0) remFacs.Add(new IrredFactor { Poly = fc.Poly, Mult = mLeft });
                    }
                    ConstaDivisor res = FinishDeg2Sample(entry, k, h2, remFacs, rng);
                    if (res != null) { h2Out = h2; return res; }
                }
            }
            return null;
        }

        private ConstaDivisor FinishDeg2Sample(FactorCacheEntry entry, int k, byte[] h2, List<IrredFactor> remFacs, Random rng)
        {
            if (remFacs.Count == 0) return null;
            int kSub2 = k - 2;
            int nFac = remFacs.Count;
            int[] order = new int[nFac];
            for (int i = 0; i < nFac; i++) order[i] = i;
            for (int i = nFac - 1; i > 0; i--)
            {
                int j = rng.Next(i + 1);
                int t = order[i]; order[i] = order[j]; order[j] = t;
            }
            bool[,] reach = new bool[nFac + 1, kSub2 + 1];
            reach[nFac, 0] = true;
            for (int idx = nFac - 1; idx >= 0; idx--)
            {
                IrredFactor fc = remFacs[order[idx]];
                int df = Deg(fc.Poly);
                for (int rem = 0; rem <= kSub2; rem++)
                {
                    for (int c = 0; c <= fc.Mult && c * df <= rem; c++)
                    {
                        if (reach[idx + 1, rem - c * df]) { reach[idx, rem] = true; break; }
                    }
                }
            }
            if (!reach[0, kSub2]) return null;

            byte[] hSub2 = new byte[] { 1 };
            int curRem = kSub2;
            for (int idx = 0; idx < nFac; idx++)
            {
                IrredFactor fc = remFacs[order[idx]];
                int df = Deg(fc.Poly);
                List<int> validC = new List<int>();
                for (int c = 0; c <= fc.Mult && c * df <= curRem; c++)
                {
                    if (reach[idx + 1, curRem - c * df]) validC.Add(c);
                }
                int chosenC = validC[rng.Next(validC.Count)];
                for (int c = 0; c < chosenC; c++) hSub2 = Mul(hSub2, fc.Poly);
                curRem -= chosenC * df;
            }

            byte[] hFull = Mul(h2, hSub2);
            byte[] remPoly;
            byte[] g = DivMod(entry.XmMinusLam, hFull, out remPoly);
            if (remPoly.Length != 0) return null;
            return new ConstaDivisor { M = entry.M, Lam = entry.Lam, DegH = k, H = hFull, G = g };
        }
    }

    public sealed class ConstaDivisor
    {
        public int M;
        public byte Lam;
        public int DegH;
        public byte[] H;
        public byte[] G;
    }

    public sealed class OrbitTable
    {
        public int Q;
        public int K;
        public int Mfull;
        public int Mlen;
        public byte Lam;
        public byte Zeta;
        public byte Zeta2;
        public bool HasRoot;
        public bool HasTwoRoots;
        public bool HasQuadDiv;
        public byte[] H2Poly;
        public int K1;
        public int K2;
        public int Sz1;
        public int Sz2;
        public int R;
        public int[] OrbitSize;
        public byte[] RepVec;
        public int[] RepU1;
        public int[] RepU2;
        public bool[] IsSub;
        public long InitMinSub;
        public long InitMinCos;
    }

    public sealed class ProjectiveSpace
    {
        public readonly GFField F;
        public readonly int K;
        public readonly int M;
        public readonly byte[] Vecs;
        public readonly int[] Offsets;

        public ProjectiveSpace(GFField f, int k)
        {
            F = f;
            K = k;
            int q = f.Q;
            Offsets = new int[k];
            int total = 0;
            for (int lead = 0; lead < k; lead++)
            {
                Offsets[lead] = total;
                int cnt = 1;
                for (int r = lead + 1; r < k; r++) cnt *= q;
                total += cnt;
            }
            M = total;
            Vecs = new byte[M * k];
            int pos = 0;
            for (int lead = 0; lead < k; lead++)
            {
                int cnt = 1;
                for (int r = lead + 1; r < k; r++) cnt *= q;
                for (int idx = 0; idx < cnt; idx++)
                {
                    int baseOff = pos * k;
                    Vecs[baseOff + lead] = 1;
                    int tmp = idx;
                    for (int r = k - 1; r > lead; r--)
                    {
                        Vecs[baseOff + r] = (byte)(tmp % q);
                        tmp /= q;
                    }
                    pos++;
                }
            }
        }

        public int NormalizePoint(byte[] pt)
        {
            int q = F.Q;
            int lead = -1;
            for (int i = 0; i < K; i++) { if (pt[i] != 0) { lead = i; break; } }
            if (lead < 0) return -1;
            byte invL = F.Inv[pt[lead]];
            int idx = Offsets[lead];
            int mult = 1;
            for (int r = K - 1; r > lead; r--)
            {
                byte digit = F.Mul[pt[r] * q + invL];
                idx += digit * mult;
                mult *= q;
            }
            return idx;
        }

        public byte DotProj(int uIdx, int pIdx)
        {
            int q = F.Q;
            int uOff = uIdx * K;
            int pOff = pIdx * K;
            byte s = 0;
            for (int r = 0; r < K; r++)
            {
                byte ur = Vecs[uOff + r];
                byte pr = Vecs[pOff + r];
                if (ur != 0 && pr != 0)
                    s = F.Add[s * q + F.Mul[ur * q + pr]];
            }
            return s;
        }
    }

    public sealed class Evaluator
    {
        private readonly GFField F;
        private readonly int K;
        private readonly int Q;

        public Evaluator(ProjectiveSpace pg)
        {
            F = pg.F;
            K = pg.K;
            Q = F.Q;
        }

        public Evaluator(GFField f, int k)
        {
            F = f;
            K = k;
            Q = F.Q;
        }

        public unsafe bool CheckCosetDistance(byte[] G, byte[] vZeta, int n, int minCosetTarget)
        {
            int w0 = 0;
            for (int j = 0; j < n; j++) if (vZeta[j] != 0) w0++;
            if (w0 < minCosetTarget) return false;

            byte[] rowMul = new byte[K * Q * n];
            for (int r = 0; r < K; r++)
            {
                for (int c = 1; c < Q; c++)
                {
                    int dst = (r * Q + c) * n;
                    int src = r * n;
                    for (int j = 0; j < n; j++)
                        rowMul[dst + j] = F.Mul[c * Q + G[src + j]];
                }
            }

            byte* stack = stackalloc byte[(K + 1) * n];
            for (int j = 0; j < n; j++) stack[j] = vZeta[j];

            fixed (byte* pAdd = F.Add)
            fixed (byte* pRM = rowMul)
            {
                return DfsCoset(0, stack, pRM, pAdd, n, minCosetTarget, true);
            }
        }

        private unsafe bool DfsCoset(int r, byte* stack, byte* pRM, byte* pAdd, int n, int minCosetTarget, bool allZeroPrefix)
        {
            byte* prev = stack + r * n;
            byte* cur = stack + (r + 1) * n;

            if (r == K - 1)
            {
                if (!allZeroPrefix)
                {
                    int w0 = 0;
                    for (int j = 0; j < n; j++) if (prev[j] != 0) w0++;
                    if (w0 < minCosetTarget) return false;
                }
                for (int c = 1; c < Q; c++)
                {
                    byte* rm = pRM + (r * Q + c) * n;
                    int w = 0;
                    for (int j = 0; j < n; j++)
                        if (pAdd[prev[j] * Q + rm[j]] != 0) w++;
                    if (w < minCosetTarget) return false;
                }
                return true;
            }
            else
            {
                for (int j = 0; j < n; j++) cur[j] = prev[j];
                if (!DfsCoset(r + 1, stack, pRM, pAdd, n, minCosetTarget, allZeroPrefix))
                    return false;

                for (int c = 1; c < Q; c++)
                {
                    byte* rm = pRM + (r * Q + c) * n;
                    for (int j = 0; j < n; j++)
                        cur[j] = pAdd[prev[j] * Q + rm[j]];
                    if (!DfsCoset(r + 1, stack, pRM, pAdd, n, minCosetTarget, false))
                        return false;
                }
                return true;
            }
        }

        public unsafe int MinWeightFast(byte[] G, int n, int abortBelow)
        {
            byte[] rowMul = new byte[K * Q * n];
            for (int r = 0; r < K; r++)
            {
                for (int c = 1; c < Q; c++)
                {
                    int dst = (r * Q + c) * n;
                    int src = r * n;
                    for (int j = 0; j < n; j++)
                        rowMul[dst + j] = F.Mul[c * Q + G[src + j]];
                }
            }

            int minW = n + 1;
            byte* stack = stackalloc byte[K * n];
            fixed (byte* pAdd = F.Add)
            fixed (byte* pRM = rowMul)
            {
                for (int lead = 0; lead < K; lead++)
                {
                    byte* cw0 = stack + lead * n;
                    byte* src = pRM + (lead * Q + 1) * n;
                    for (int j = 0; j < n; j++) cw0[j] = src[j];

                    if (lead == K - 1)
                    {
                        int w = 0;
                        for (int j = 0; j < n; j++) if (cw0[j] != 0) w++;
                        if (w < minW) { minW = w; if (minW < abortBelow) return minW; }
                    }
                    else
                    {
                        int res = DfsFast(lead + 1, stack, pRM, pAdd, n, abortBelow, ref minW);
                        if (res < abortBelow) return res;
                    }
                }
            }
            return minW;
        }

        private unsafe int DfsFast(int r, byte* stack, byte* pRM, byte* pAdd, int n, int abortBelow, ref int minW)
        {
            byte* prev = stack + (r - 1) * n;
            byte* cur = stack + r * n;
            if (r == K - 1)
            {
                int w0 = 0;
                for (int j = 0; j < n; j++) if (prev[j] != 0) w0++;
                if (w0 < minW) { minW = w0; if (minW < abortBelow) return minW; }
                for (int c = 1; c < Q; c++)
                {
                    byte* rm = pRM + (r * Q + c) * n;
                    int w = 0;
                    for (int j = 0; j < n; j++)
                        if (pAdd[prev[j] * Q + rm[j]] != 0) w++;
                    if (w < minW) { minW = w; if (minW < abortBelow) return minW; }
                }
                return minW;
            }
            else
            {
                for (int j = 0; j < n; j++) cur[j] = prev[j];
                int res0 = DfsFast(r + 1, stack, pRM, pAdd, n, abortBelow, ref minW);
                if (res0 < abortBelow) return res0;

                for (int c = 1; c < Q; c++)
                {
                    byte* rm = pRM + (r * Q + c) * n;
                    for (int j = 0; j < n; j++)
                        cur[j] = pAdd[prev[j] * Q + rm[j]];
                    int res = DfsFast(r + 1, stack, pRM, pAdd, n, abortBelow, ref minW);
                    if (res < abortBelow) return res;
                }
                return minW;
            }
        }

        public unsafe int EvaluateFull(byte[] G, int n, int[] W, int[] Hist)
        {
            Array.Clear(Hist, 0, n + 1);
            byte[] rowMul = new byte[K * Q * n];
            for (int r = 0; r < K; r++)
            {
                for (int c = 1; c < Q; c++)
                {
                    int dst = (r * Q + c) * n;
                    int src = r * n;
                    for (int j = 0; j < n; j++)
                        rowMul[dst + j] = F.Mul[c * Q + G[src + j]];
                }
            }

            int pos = 0;
            int minW = n + 1;
            byte* stack = stackalloc byte[K * n];
            fixed (byte* pAdd = F.Add)
            fixed (byte* pRM = rowMul)
            fixed (int* pW = W)
            fixed (int* pH = Hist)
            {
                for (int lead = 0; lead < K; lead++)
                {
                    byte* cw0 = stack + lead * n;
                    byte* src = pRM + (lead * Q + 1) * n;
                    for (int j = 0; j < n; j++) cw0[j] = src[j];

                    if (lead == K - 1)
                    {
                        int w = 0;
                        for (int j = 0; j < n; j++) if (cw0[j] != 0) w++;
                        pW[pos++] = w;
                        pH[w]++;
                        if (w < minW) minW = w;
                    }
                    else
                    {
                        DfsFull(lead + 1, stack, pRM, pAdd, n, pW, pH, ref pos, ref minW);
                    }
                }
            }
            return minW;
        }

        private unsafe void DfsFull(int r, byte* stack, byte* pRM, byte* pAdd, int n, int* pW, int* pH, ref int pos, ref int minW)
        {
            byte* prev = stack + (r - 1) * n;
            byte* cur = stack + r * n;
            if (r == K - 1)
            {
                int w0 = 0;
                for (int j = 0; j < n; j++) if (prev[j] != 0) w0++;
                pW[pos++] = w0;
                pH[w0]++;
                if (w0 < minW) minW = w0;

                for (int c = 1; c < Q; c++)
                {
                    byte* rm = pRM + (r * Q + c) * n;
                    int w = 0;
                    for (int j = 0; j < n; j++)
                        if (pAdd[prev[j] * Q + rm[j]] != 0) w++;
                    pW[pos++] = w;
                    pH[w]++;
                    if (w < minW) minW = w;
                }
            }
            else
            {
                for (int j = 0; j < n; j++) cur[j] = prev[j];
                DfsFull(r + 1, stack, pRM, pAdd, n, pW, pH, ref pos, ref minW);

                for (int c = 1; c < Q; c++)
                {
                    byte* rm = pRM + (r * Q + c) * n;
                    for (int j = 0; j < n; j++)
                        cur[j] = pAdd[prev[j] * Q + rm[j]];
                    DfsFull(r + 1, stack, pRM, pAdd, n, pW, pH, ref pos, ref minW);
                }
            }
        }

        public unsafe int CollectLowWeightProjective(
            byte[] G, int n, int d0, bool collect1, bool collect2, int cap0, int cap1, int cap2,
            out List<byte[]> bad0, out List<byte[]> bad1, out List<byte[]> bad2)
        {
            bad0 = new List<byte[]>();
            bad1 = new List<byte[]>();
            bad2 = new List<byte[]>();
            byte[] rowMul = new byte[K * Q * n];
            for (int r = 0; r < K; r++)
            {
                for (int c = 1; c < Q; c++)
                {
                    int dst = (r * Q + c) * n;
                    int src = r * n;
                    for (int j = 0; j < n; j++)
                        rowMul[dst + j] = F.Mul[c * Q + G[src + j]];
                }
            }
            int minW = n + 1;
            byte* stack = stackalloc byte[K * n];
            byte* coefStack = stackalloc byte[K];
            fixed (byte* pAdd = F.Add)
            fixed (byte* pRM = rowMul)
            {
                for (int lead = 0; lead < K; lead++)
                {
                    for (int r = 0; r < lead; r++) coefStack[r] = 0;
                    coefStack[lead] = 1;
                    byte* cw0 = stack + lead * n;
                    byte* src = pRM + (lead * Q + 1) * n;
                    for (int j = 0; j < n; j++) cw0[j] = src[j];
                    if (lead == K - 1)
                    {
                        int w = 0;
                        for (int j = 0; j < n; j++) if (cw0[j] != 0) w++;
                        if (w < minW) minW = w;
                        RecordCoefIfMatch(w, d0, coefStack, collect1, collect2, cap0, cap1, cap2, bad0, bad1, bad2);
                    }
                    else
                    {
                        DfsCollect(lead + 1, stack, coefStack, pRM, pAdd, n, d0, collect1, collect2, cap0, cap1, cap2, bad0, bad1, bad2, ref minW);
                    }
                }
            }
            return minW;
        }

        private unsafe void RecordCoefIfMatch(
            int w, int d0, byte* coefStack, bool collect1, bool collect2, int cap0, int cap1, int cap2,
            List<byte[]> bad0, List<byte[]> bad1, List<byte[]> bad2)
        {
            if (w == d0 && bad0.Count < cap0)
            {
                byte[] v = new byte[K];
                for (int i = 0; i < K; i++) v[i] = coefStack[i];
                bad0.Add(v);
            }
            else if (collect1 && w == d0 + 1 && bad1.Count < cap1)
            {
                byte[] v = new byte[K];
                for (int i = 0; i < K; i++) v[i] = coefStack[i];
                bad1.Add(v);
            }
            else if (collect2 && w == d0 + 2 && bad2.Count < cap2)
            {
                byte[] v = new byte[K];
                for (int i = 0; i < K; i++) v[i] = coefStack[i];
                bad2.Add(v);
            }
        }

        private unsafe void DfsCollect(
            int r, byte* stack, byte* coefStack, byte* pRM, byte* pAdd, int n, int d0,
            bool collect1, bool collect2, int cap0, int cap1, int cap2,
            List<byte[]> bad0, List<byte[]> bad1, List<byte[]> bad2, ref int minW)
        {
            byte* prev = stack + (r - 1) * n;
            byte* cur = stack + r * n;
            if (r == K - 1)
            {
                coefStack[r] = 0;
                int w0 = 0;
                for (int j = 0; j < n; j++) if (prev[j] != 0) w0++;
                if (w0 < minW) minW = w0;
                RecordCoefIfMatch(w0, d0, coefStack, collect1, collect2, cap0, cap1, cap2, bad0, bad1, bad2);

                for (int c = 1; c < Q; c++)
                {
                    coefStack[r] = (byte)c;
                    byte* rm = pRM + (r * Q + c) * n;
                    int w = 0;
                    for (int j = 0; j < n; j++) if (pAdd[prev[j] * Q + rm[j]] != 0) w++;
                    if (w < minW) minW = w;
                    RecordCoefIfMatch(w, d0, coefStack, collect1, collect2, cap0, cap1, cap2, bad0, bad1, bad2);
                }
            }
            else
            {
                coefStack[r] = 0;
                for (int j = 0; j < n; j++) cur[j] = prev[j];
                DfsCollect(r + 1, stack, coefStack, pRM, pAdd, n, d0, collect1, collect2, cap0, cap1, cap2, bad0, bad1, bad2, ref minW);

                for (int c = 1; c < Q; c++)
                {
                    coefStack[r] = (byte)c;
                    byte* rm = pRM + (r * Q + c) * n;
                    for (int j = 0; j < n; j++) cur[j] = pAdd[prev[j] * Q + rm[j]];
                    DfsCollect(r + 1, stack, coefStack, pRM, pAdd, n, d0, collect1, collect2, cap0, cap1, cap2, bad0, bad1, bad2, ref minW);
                }
            }
        }
    }

    public sealed class BoundInfo
    {
        public int N;
        public int K;
        public int LB;
        public int UB;
    }

    public sealed class SeedItem
    {
        public int D;
        public long Pen;
        public byte[] G;
    }

    public static class Program
    {
        private static readonly object FileLock = new object();
        private static string OutputDir;
        private static int PrimaryTargetN = -1;
        private static bool NoDirectAtN = false;
        private static int s_cosetSaGate = 0;

        public static void Main(string[] args)
        {
            s_cosetSaGate = 0;
            int q = 5, n = 73, k = 7, dTarget = 51, seconds = 20, threads = 16;
            string outDir = "results\\candidates";
            string boundsCsv = "";
            string mode = "all";
            string seedFile = "";
            string seedBlocks = "";
            string seedMode = "eigen_scan";
            int expectedDBase = 0;
            int preferM = 0;
            int preferS = -1;
            bool preferCodim2 = false;
            bool preferNonPower = false;

            for (int i = 0; i < args.Length; i++)
            {
                string a = args[i];
                if (a == "--q" && i + 1 < args.Length) q = int.Parse(args[++i]);
                else if (a == "--n" && i + 1 < args.Length) n = int.Parse(args[++i]);
                else if (a == "--k" && i + 1 < args.Length) k = int.Parse(args[++i]);
                else if (a == "--dtarget" && i + 1 < args.Length) dTarget = int.Parse(args[++i]);
                else if (a == "--seconds" && i + 1 < args.Length) seconds = int.Parse(args[++i]);
                else if (a == "--threads" && i + 1 < args.Length) threads = int.Parse(args[++i]);
                else if (a == "--outdir" && i + 1 < args.Length) outDir = args[++i];
                else if (a == "--bounds" && i + 1 < args.Length) boundsCsv = args[++i];
                else if (a == "--mode" && i + 1 < args.Length) mode = args[++i];
                else if (a == "--seedfile" && i + 1 < args.Length) seedFile = args[++i];
                else if (a == "--seedblocks" && i + 1 < args.Length) seedBlocks = args[++i];
                else if (a == "--seedmode" && i + 1 < args.Length) seedMode = args[++i];
                else if (a == "--expectedd" && i + 1 < args.Length) expectedDBase = int.Parse(args[++i]);
                else if (a == "--prefer-m" && i + 1 < args.Length) preferM = int.Parse(args[++i]);
                else if (a == "--prefer-s" && i + 1 < args.Length) preferS = int.Parse(args[++i]);
                else if (a == "--prefer-codim2") preferCodim2 = true;
                else if (a == "--prefer-nonpower") preferNonPower = true;
                else if (a == "--no-direct-at-n") NoDirectAtN = true;
            }

            PrimaryTargetN = n;
            OutputDir = outDir;
            Directory.CreateDirectory(OutputDir);

            Dictionary<int, BoundInfo> extraBounds = new Dictionary<int, BoundInfo>();
            extraBounds[n] = new BoundInfo { N = n, K = k, LB = dTarget - 1, UB = n };
            if (!string.IsNullOrEmpty(boundsCsv))
            {
                string[] parts = boundsCsv.Split(new char[] { ',' }, StringSplitOptions.RemoveEmptyEntries);
                foreach (string part in parts)
                {
                    string[] tok = part.Split(':');
                    if (tok.Length == 3)
                    {
                        int bn = int.Parse(tok[0]);
                        int blb = int.Parse(tok[1]);
                        int bub = int.Parse(tok[2]);
                        extraBounds[bn] = new BoundInfo { N = bn, K = k, LB = blb, UB = bub };
                    }
                }
            }

            GFField field = new GFField(q);
            if (!string.IsNullOrEmpty(seedFile))
            {
                RunSeedMode(field, seedFile, seedMode, seedBlocks, expectedDBase, n, k, dTarget, seconds, threads, extraBounds);
                return;
            }
            long fullMLong = 0;
            long pPow = 1;
            for (int r = 0; r < k; r++) { fullMLong += pPow; pPow *= q; }
            long subMLong = 0;
            pPow = 1;
            for (int r = 0; r < k - 1; r++) { subMLong += pPow; pPow *= q; }

            ProjectiveSpace pg = (fullMLong <= 450000) ? new ProjectiveSpace(field, k) : null;
            ProjectiveSpace pgSub = (k >= 3 && subMLong <= 450000) ? new ProjectiveSpace(field, k - 1) : null;
            PolyGF polyGF = new PolyGF(field);

            Console.WriteLine(string.Format(
                "[CodeHunter] Start GF({0}) [{1}, {2}] d_target>={3} (M={4}, M_sub={5}) | threads={6} | time={7}s | mode={8}",
                q, n, k, dTarget, fullMLong, subMLong, threads, seconds, mode));

            Stopwatch sw = Stopwatch.StartNew();
            long deadlineMs = (long)seconds * 1000L;

            Random preRng = new Random(1234567);
            HashSet<int> mSet = new HashSet<int>();
            int maxSmallM = Math.Min(56, n + 20);
            for (int m = 2; m <= maxSmallM; m++) mSet.Add(m);
            int maxM = 245;
            for (int n0 = Math.Max(k - 1, n - 5); n0 <= n + 4; n0++)
            {
                for (int l = 1; l <= 12; l++)
                {
                    if (n0 % l == 0)
                    {
                        int m = n0 / l;
                        if (m >= 2 && m <= maxM) mSet.Add(m);
                    }
                }
            }
            for (int m = Math.Max(k, n); m <= Math.Min(maxM, n + 30); m++) mSet.Add(m);

            List<FactorCacheEntry> factorEntries = new List<FactorCacheEntry>();
            Dictionary<int, List<FactorCacheEntry>> entriesByM = new Dictionary<int, List<FactorCacheEntry>>();
            Dictionary<long, FactorCacheEntry> entryByMLam = new Dictionary<long, FactorCacheEntry>();
            ConcurrentDictionary<string, OrbitTable> orbitCache = new ConcurrentDictionary<string, OrbitTable>();
            int totalCapCount = 0;

            foreach (int m in mSet)
            {
                List<FactorCacheEntry> listM = new List<FactorCacheEntry>();
                for (byte lam = 1; lam < q; lam++)
                {
                    FactorCacheEntry fe = polyGF.BuildFactorEntry(m, lam, k, preRng);
                    factorEntries.Add(fe);
                    listM.Add(fe);
                    entryByMLam[((long)m << 8) | lam] = fe;
                    if (m >= k && fe.CanMakeDeg.Length > k && fe.CanMakeDeg[k]) totalCapCount++;
                }
                entriesByM[m] = listM;
            }
            Console.WriteLine(string.Format(
                "[Algebra Precompute @ {0:F2}s] entries={1}, kCapable={2}, mCount={3}",
                sw.Elapsed.TotalSeconds, factorEntries.Count, totalCapCount, mSet.Count));

            int globalBestMinW = 0;
            long globalBestPenalty = long.MaxValue;
            byte[] globalBestG = null;
            int eigenSubBestD = 0;
            int eigenSubHits = 0;
            int eigenCosetBest = 0;
            object bestLock = new object();
            int hitsCount = 0;
            List<SeedItem> topSeeds = new List<SeedItem>();

            long stage1EndMs = (mode == "tabu") ? 0 : (pg == null || mode == "qt" || mode == "mt" || mode == "eigen" || mode == "orbit") ? deadlineMs : (long)(deadlineMs * 0.65);

            if (stage1EndMs > 0)
            {
                Parallel.For(0, threads, new ParallelOptions { MaxDegreeOfParallelism = threads }, tid =>
                {
                    Random rng = new Random(unchecked(Environment.TickCount * 397 ^ (tid * 104729 + n * 31 + k * 7)));
                    PolyGF tPoly = new PolyGF(field);
                    Evaluator evalFull = new Evaluator(field, k);
                    Evaluator evalSub = (pgSub != null) ? new Evaluator(field, k - 1) : null;
                    int[] W = (pg != null) ? new int[pg.M] : null;
                    int[] Wsub = (pgSub != null) ? new int[pgSub.M] : null;
                    int[] Hist = new int[n + 64];

                    while (sw.ElapsedMilliseconds < stage1EndMs)
                    {
                        bool canOrbit = (fullMLong <= 6800000 && (mode == "orbit" || (mode == "all" && (pg == null || (tid % 2 == 0)))));
                        bool canEigen = (pgSub != null && (mode == "eigen" || (mode == "all" && (tid % 4 == 1))));
                        if (canOrbit)
                        {
                            RunOrbitJointQTOnce(field, tPoly, pg, evalFull, evalSub, entryByMLam, entriesByM, orbitCache,
                                fullMLong, n, k, dTarget, preferM, preferS, preferCodim2, preferNonPower, extraBounds, rng, W, Hist, topSeeds,
                                ref hitsCount, bestLock, ref globalBestMinW, ref globalBestPenalty, ref globalBestG,
                                ref eigenSubBestD, ref eigenSubHits, sw, stage1EndMs, threads);
                        }
                        else if (canEigen)
                        {
                            RunEigenConstXOnce(field, tPoly, pgSub, evalSub, evalFull, factorEntries, entriesByM, entryByMLam,
                                n, k, dTarget, preferM, preferS, extraBounds, rng, Wsub, Hist, ref hitsCount, bestLock,
                                ref globalBestMinW, ref globalBestPenalty, ref globalBestG,
                                ref eigenSubBestD, ref eigenSubHits, ref eigenCosetBest, sw, stage1EndMs);
                        }
                        else if (pg != null)
                        {
                            bool doMT = (mode == "mt") || (mode == "all" && (tid % 3 == 2));
                            if (doMT)
                            {
                                RunTrueMultiTwistedOnce(field, tPoly, pg, evalFull, factorEntries, n, k, dTarget, extraBounds, rng, W, Hist,
                                    topSeeds, ref hitsCount, bestLock, ref globalBestMinW, ref globalBestPenalty, ref globalBestG, sw, stage1EndMs);
                            }
                            else
                            {
                                RunTrueQuasiTwistedOnce(field, tPoly, pg, evalFull, factorEntries, entriesByM, n, k, dTarget, extraBounds, rng, W, Hist,
                                    topSeeds, ref hitsCount, bestLock, ref globalBestMinW, ref globalBestPenalty, ref globalBestG, sw, stage1EndMs);
                            }
                        }
                        else
                        {
                            break;
                        }
                    }
                });
            }

            Console.WriteLine(string.Format(
                "[Stage 1 Done @ {0:F1}s] Best d={1}, bestPenalty={2}, topSeeds={3}, hits={4} | EigenSubBestD={5}, EigenSubHits={6}, EigenCosetBest={7}",
                sw.Elapsed.TotalSeconds, globalBestMinW, globalBestPenalty, topSeeds.Count, hitsCount, eigenSubBestD, eigenSubHits, eigenCosetBest));

            if (pg != null && sw.ElapsedMilliseconds < deadlineMs && mode != "qt" && mode != "mt" && mode != "eigen" && mode != "orbit")
            {
                List<byte[]> seedPool = new List<byte[]>();
                lock (bestLock)
                {
                    if (globalBestG != null) seedPool.Add(globalBestG);
                    for (int i = 0; i < topSeeds.Count; i++) seedPool.Add(topSeeds[i].G);
                }

                Parallel.For(0, threads, new ParallelOptions { MaxDegreeOfParallelism = threads }, tid =>
                {
                    Random rng = new Random(unchecked(Environment.TickCount * 7919 ^ (tid * 1299709 + n * 17 + k * 13)));
                    Evaluator eval = new Evaluator(pg);
                    int[] W = new int[pg.M];
                    int[] Hist = new int[n + 64];

                    int iterSeed = 0;
                    while (sw.ElapsedMilliseconds < deadlineMs)
                    {
                        byte[] startG;
                        if (seedPool.Count > 0 && iterSeed % 4 != 3)
                        {
                            startG = (byte[])seedPool[(tid + iterSeed) % seedPool.Count].Clone();
                            if (iterSeed > 0)
                            {
                                int mutCols = 1 + rng.Next(3);
                                for (int mc = 0; mc < mutCols; mc++)
                                {
                                    int col = rng.Next(n);
                                    int pIdx = rng.Next(pg.M);
                                    for (int r = 0; r < k; r++) startG[r * n + col] = pg.Vecs[pIdx * k + r];
                                }
                            }
                        }
                        else
                        {
                            startG = BuildGreedyFullRankMatrix(field, pg, k, n, dTarget, rng, W);
                        }
                        iterSeed++;

                        RunGuidedProjectiveTabu(field, pg, eval, startG, n, k, dTarget, extraBounds, rng, W, Hist,
                            ref hitsCount, bestLock, ref globalBestMinW, ref globalBestPenalty, ref globalBestG, sw, deadlineMs);
                    }
                });
            }

            Console.WriteLine(string.Format(
                "[CodeHunter Done @ {0:F1}s] GF({1}) [{2},{3}] BestMinW={4} (target>={5}), BestPen={6}, TotalHits={7}",
                sw.Elapsed.TotalSeconds, q, n, k, globalBestMinW, dTarget, globalBestPenalty, hitsCount));
        }

        private static void OfferSeed(
            byte[] G, int dExact, long pen, int dTarget,
            List<SeedItem> topSeeds, object bestLock,
            ref int globalBestMinW, ref long globalBestPenalty, ref byte[] globalBestG)
        {
            lock (bestLock)
            {
                if (dExact > globalBestMinW || (dExact == globalBestMinW && pen < globalBestPenalty))
                {
                    globalBestMinW = dExact;
                    globalBestPenalty = pen;
                    globalBestG = (byte[])G.Clone();
                }
                if (dExact >= dTarget - 3)
                {
                    if (topSeeds.Count < 48)
                    {
                        topSeeds.Add(new SeedItem { D = dExact, Pen = pen, G = (byte[])G.Clone() });
                        topSeeds.Sort(delegate(SeedItem a, SeedItem b)
                        {
                            if (a.D != b.D) return b.D.CompareTo(a.D);
                            return a.Pen.CompareTo(b.Pen);
                        });
                    }
                    else
                    {
                        SeedItem worst = topSeeds[topSeeds.Count - 1];
                        if (dExact > worst.D || (dExact == worst.D && pen < worst.Pen))
                        {
                            topSeeds[topSeeds.Count - 1] = new SeedItem { D = dExact, Pen = pen, G = (byte[])G.Clone() };
                            topSeeds.Sort(delegate(SeedItem a, SeedItem b)
                            {
                                if (a.D != b.D) return b.D.CompareTo(a.D);
                                return a.Pen.CompareTo(b.Pen);
                            });
                        }
                    }
                }
            }
        }

        private static void FillConstacyclicBlock(GFField f, PolyGF polyGF, int k, int m, byte lam, byte[] polyA, byte[] G, int totalCols, int colOffset)
        {
            int q = f.Q;
            byte[] row = new byte[m];
            for (int j = 0; j < m && j < polyA.Length; j++) row[j] = polyA[j];
            for (int j = 0; j < m; j++) G[colOffset + j] = row[j];

            for (int r = 1; r < k; r++)
            {
                byte[] nextRow = new byte[m];
                nextRow[0] = f.Mul[lam * q + row[m - 1]];
                for (int j = 1; j < m; j++) nextRow[j] = row[j - 1];
                for (int j = 0; j < m; j++) G[r * totalCols + colOffset + j] = nextRow[j];
                row = nextRow;
            }
        }

        private static byte[] BuildXmMinusLam(GFField f, int m, byte lam)
        {
            byte[] p = new byte[m + 1];
            p[m] = 1;
            p[0] = f.Neg[lam];
            return p;
        }

        private static void RunEigenConstXOnce(
            GFField f, PolyGF polyGF, ProjectiveSpace pgSub, Evaluator evalSub, Evaluator evalFull,
            List<FactorCacheEntry> factorEntries, Dictionary<int, List<FactorCacheEntry>> entriesByM,
            Dictionary<long, FactorCacheEntry> entryByMLam,
            int n, int k, int dTarget, int preferM, int preferS, Dictionary<int, BoundInfo> extraBounds, Random rng, int[] Wsub, int[] Hist,
            ref int hitsCount, object bestLock,
            ref int globalBestMinW, ref long globalBestPenalty, ref byte[] globalBestG,
            ref int eigenSubBestD, ref int eigenSubHits, ref int eigenCosetBest,
            Stopwatch sw, long stageEndMs)
        {
            int q = f.Q;
            int kSub = k - 1;

            // Choose repetition tail s in {1, 2, 3} (or preferS)
            int sRoll = rng.Next(100);
            int s = (sRoll < 65) ? 1 : (sRoll < 90) ? 2 : 3;
            if (preferM > 0 && preferS >= 1 && (n - preferS) >= kSub && (n - preferS) % preferM == 0 && rng.Next(100) < 75)
                s = preferS;
            int n0 = n - s;
            if (n0 < kSub) { s = 1; n0 = n - 1; }
            if (n0 < kSub) return;

            // Choose eigen-root zeta in {1..q-1} (zeta=1 ~ 55%, zeta!=1 ~ 45%)
            byte zeta = (q == 2 || rng.Next(100) < 55) ? (byte)1 : (byte)(1 + rng.Next(q - 1));

            bool useUniformQT = (preferM > 0 && rng.Next(100) < 88) || (rng.Next(100) < 75);
            int[] blockLens;
            byte[] blockLams;
            byte[][] blockGs;
            byte[][] blockXms;
            byte[][] mults;
            int[] multDegs;
            int[] freeBlocks;

            if (useUniformQT)
            {
                // Find m >= kSub dividing n0 with l = n0 / m >= 2 (prefer l in 2..12)
                List<int> validMs = new List<int>();
                foreach (KeyValuePair<int, List<FactorCacheEntry>> kv in entriesByM)
                {
                    int mm = kv.Key;
                    if (mm >= kSub && n0 % mm == 0 && (n0 / mm) >= 2 && (n0 / mm) <= 16)
                    {
                        byte lam = f.Pow(zeta, mm);
                        FactorCacheEntry fe;
                        if (entryByMLam.TryGetValue(((long)mm << 8) | lam, out fe))
                        {
                            if (fe.CanMakeDeg.Length > kSub && fe.CanMakeDeg[kSub]) validMs.Add(mm);
                        }
                    }
                }
                if (validMs.Count == 0) return;
                int m = (preferM > 0 && validMs.Contains(preferM) && rng.Next(100) < 85) ? preferM : validMs[rng.Next(validMs.Count)];
                int l = n0 / m;
                byte lamM = f.Pow(zeta, m);
                FactorCacheEntry feM = entryByMLam[((long)m << 8) | lamM];
                ConstaDivisor cd = polyGF.SampleDivisorAvoidingRoot(feM, kSub, zeta, rng);
                if (cd == null) return;

                blockLens = new int[l];
                blockLams = new byte[l];
                blockGs = new byte[l][];
                blockXms = new byte[l][];
                mults = new byte[l][];
                multDegs = new byte[l].Length > 0 ? new int[l] : new int[0];
                freeBlocks = new int[l - 1];

                byte[] xm = BuildXmMinusLam(f, m, lamM);
                for (int b = 0; b < l; b++)
                {
                    blockLens[b] = m;
                    blockLams[b] = lamM;
                    blockGs[b] = cd.G;
                    blockXms[b] = xm;
                    multDegs[b] = kSub;
                    if (b == 0) mults[b] = new byte[] { 1 };
                    else
                    {
                        mults[b] = new byte[kSub];
                        for (int j = 0; j < kSub; j++) mults[b][j] = (byte)rng.Next(q);
                        freeBlocks[b - 1] = b;
                    }
                }
            }
            else
            {
                // Non-uniform Multi-Twisted base C2: kSub = k1 + k2
                if (kSub < 2) return;
                int k1 = rng.Next(1, kSub);
                int k2 = kSub - k1;
                ConstaDivisor d1 = null, d2 = null;
                int c1 = 1, c2 = 1;
                for (int tries = 0; tries < 40; tries++)
                {
                    FactorCacheEntry fe1 = factorEntries[rng.Next(factorEntries.Count)];
                    if (fe1.M < k1 || fe1.Lam != f.Pow(zeta, fe1.M) || fe1.CanMakeDeg.Length <= k1 || !fe1.CanMakeDeg[k1]) continue;
                    int maxC1 = (n0 - k2) / fe1.M;
                    if (maxC1 < 1) continue;
                    int tc1 = rng.Next(1, maxC1 + 1);
                    int rem = n0 - tc1 * fe1.M;
                    if (rem < k2) continue;
                    // Pick m2 dividing rem
                    List<int> m2Cands = new List<int>();
                    foreach (int mm in entriesByM.Keys)
                    {
                        if (mm >= k2 && rem % mm == 0 && (rem / mm) >= 1)
                        {
                            byte l2 = f.Pow(zeta, mm);
                            FactorCacheEntry fe2;
                            if (entryByMLam.TryGetValue(((long)mm << 8) | l2, out fe2) && fe2.CanMakeDeg.Length > k2 && fe2.CanMakeDeg[k2])
                                m2Cands.Add(mm);
                        }
                    }
                    if (m2Cands.Count == 0) continue;
                    int m2 = m2Cands[rng.Next(m2Cands.Count)];
                    int tc2 = rem / m2;
                    if (tc1 + tc2 > 14) continue;
                    FactorCacheEntry fe2Sel = entryByMLam[((long)m2 << 8) | f.Pow(zeta, m2)];
                    ConstaDivisor a = polyGF.SampleDivisorAvoidingRoot(fe1, k1, zeta, rng);
                    ConstaDivisor b = polyGF.SampleDivisorAvoidingRoot(fe2Sel, k2, zeta, rng);
                    if (a == null || b == null) continue;
                    if (PolyGF.Deg(polyGF.Gcd(a.H, b.H)) != 0) continue;
                    d1 = a; d2 = b; c1 = tc1; c2 = tc2; break;
                }
                if (d1 == null) return;

                int totalB = c1 + c2;
                blockLens = new int[totalB];
                blockLams = new byte[totalB];
                blockGs = new byte[totalB][];
                blockXms = new byte[totalB][];
                mults = new byte[totalB][];
                multDegs = new int[totalB];
                List<int> fb = new List<int>();
                byte[] xm1 = BuildXmMinusLam(f, d1.M, d1.Lam);
                byte[] xm2 = BuildXmMinusLam(f, d2.M, d2.Lam);
                for (int i = 0; i < c1; i++)
                {
                    blockLens[i] = d1.M; blockLams[i] = d1.Lam; blockGs[i] = d1.G; blockXms[i] = xm1; multDegs[i] = k1;
                    if (i == 0) mults[i] = new byte[] { 1 };
                    else { mults[i] = new byte[k1]; for (int j = 0; j < k1; j++) mults[i][j] = (byte)rng.Next(q); fb.Add(i); }
                }
                for (int i = 0; i < c2; i++)
                {
                    int idx = c1 + i;
                    blockLens[idx] = d2.M; blockLams[idx] = d2.Lam; blockGs[idx] = d2.G; blockXms[idx] = xm2; multDegs[idx] = k2;
                    if (i == 0) mults[idx] = new byte[] { 1 };
                    else { mults[idx] = new byte[k2]; for (int j = 0; j < k2; j++) mults[idx][j] = (byte)rng.Next(q); fb.Add(idx); }
                }
                freeBlocks = fb.ToArray();
            }

            // Build initial G2 (kSub x n0)
            int numBlocks = blockLens.Length;
            int[] blockOffsets = new int[numBlocks];
            int offAcc = 0;
            for (int b = 0; b < numBlocks; b++) { blockOffsets[b] = offAcc; offAcc += blockLens[b]; }

            byte[] G2 = new byte[kSub * n0];
            for (int b = 0; b < numBlocks; b++)
            {
                byte[] ab = (mults[b].Length == 1 && mults[b][0] == 1)
                    ? blockGs[b]
                    : polyGF.MulMod(blockGs[b], PolyGF.Trim(mults[b]), blockXms[b]);
                FillConstacyclicBlock(f, polyGF, kSub, blockLens[b], blockLams[b], ab, G2, n0, blockOffsets[b]);
            }
            if (f.Rank(G2, kSub, n0) != kSub) return;

            int curD = evalSub.EvaluateFull(G2, n0, Wsub, Hist);
            long curPen = ComputePenalty(Hist, n0, dTarget);
            lock (bestLock) { if (curD > eigenSubBestD) eigenSubBestD = curD; }

            if (curD >= dTarget)
            {
                Interlocked.Increment(ref eigenSubHits);
                if (ScanEigenCosets(f, evalSub, evalFull, G2, n0, n, k, s, zeta, blockLens, blockOffsets, dTarget, extraBounds, rng, Hist, ref hitsCount, bestLock, ref globalBestMinW, ref globalBestPenalty, ref globalBestG, sw, stageEndMs))
                    return;
            }

            if (freeBlocks.Length == 0) return;

            int steps = (pgSub.M <= 60000) ? 350 : 180;
            for (int st = 0; st < steps && sw.ElapsedMilliseconds < stageEndMs; st++)
            {
                int bIdx = freeBlocks[rng.Next(freeBlocks.Length)];
                int cIdx = rng.Next(mults[bIdx].Length);
                byte oldVal = mults[bIdx][cIdx];
                mults[bIdx][cIdx] = (byte)((oldVal + 1 + rng.Next(q - 1)) % q);

                int m = blockLens[bIdx];
                byte[] backup = new byte[kSub * m];
                for (int r = 0; r < kSub; r++)
                    for (int j = 0; j < m; j++) backup[r * m + j] = G2[r * n0 + blockOffsets[bIdx] + j];

                byte[] ab = polyGF.MulMod(blockGs[bIdx], PolyGF.Trim(mults[bIdx]), blockXms[bIdx]);
                FillConstacyclicBlock(f, polyGF, kSub, m, blockLams[bIdx], ab, G2, n0, blockOffsets[bIdx]);

                int minFast = evalSub.MinWeightFast(G2, n0, Math.Min(curD - 1, dTarget - 1));
                if (minFast < Math.Min(curD - 1, dTarget - 1) && rng.Next(12) != 0)
                {
                    mults[bIdx][cIdx] = oldVal;
                    for (int r = 0; r < kSub; r++)
                        for (int j = 0; j < m; j++) G2[r * n0 + blockOffsets[bIdx] + j] = backup[r * m + j];
                    continue;
                }

                int newD = evalSub.EvaluateFull(G2, n0, Wsub, Hist);
                long newPen = ComputePenalty(Hist, n0, dTarget);

                bool accept = (newD > curD) || (newD == curD && newPen <= curPen);
                if (!accept && newD >= curD - 1 && st < steps / 2 && rng.Next(18) == 0) accept = true;

                if (accept)
                {
                    curD = newD;
                    curPen = newPen;
                    lock (bestLock) { if (curD > eigenSubBestD) eigenSubBestD = curD; }
                    if (newD >= dTarget)
                    {
                        Interlocked.Increment(ref eigenSubHits);
                        if (ScanEigenCosets(f, evalSub, evalFull, G2, n0, n, k, s, zeta, blockLens, blockOffsets, dTarget, extraBounds, rng, Hist, ref hitsCount, bestLock, ref globalBestMinW, ref globalBestPenalty, ref globalBestG, sw, stageEndMs))
                            return;
                    }
                }
                else
                {
                    mults[bIdx][cIdx] = oldVal;
                    for (int r = 0; r < kSub; r++)
                        for (int j = 0; j < m; j++) G2[r * n0 + blockOffsets[bIdx] + j] = backup[r * m + j];
                }
            }
        }

        private static bool ScanEigenCosets(
            GFField f, Evaluator evalSub, Evaluator evalFull, byte[] G2, int n0, int n, int k, int s, byte zeta,
            int[] blockLens, int[] blockOffsets, int dTarget, Dictionary<int, BoundInfo> extraBounds, Random rng, int[] Hist,
            ref int hitsCount, object bestLock, ref int globalBestMinW, ref long globalBestPenalty, ref byte[] globalBestG,
            Stopwatch sw, long stageEndMs)
        {
            int q = f.Q;
            int kSub = k - 1;
            int numBlocks = blockLens.Length;
            int minCosetTarget = dTarget - s;
            if (minCosetTarget < 1) minCosetTarget = 1;

            // Precompute eigen-basis vectors e_{zeta, m_b} for each block b
            byte[][] eigenBlocks = new byte[numBlocks][];
            for (int b = 0; b < numBlocks; b++)
            {
                int m = blockLens[b];
                eigenBlocks[b] = new byte[m];
                byte cur = 1;
                for (int col = m - 1; col >= 0; col--)
                {
                    eigenBlocks[b][col] = cur;
                    cur = f.Mul[cur * q + zeta];
                }
            }

            // Compute projective count (q^numBlocks - 1)/(q - 1)
            long totalProj = 0;
            long powQ = 1;
            for (int b = 0; b < numBlocks; b++)
            {
                totalProj += powQ;
                if (totalProj > 6000) break;
                powQ *= q;
            }

            byte[] vZeta = new byte[n0];
            byte[] cVec = new byte[numBlocks];
            int maxScan = (totalProj <= 8000) ? (int)totalProj : 3000;

            for (int trial = 0; trial < maxScan && sw.ElapsedMilliseconds < stageEndMs; trial++)
            {
                if (totalProj <= 8000)
                {
                    // Exact enumeration over PG(numBlocks - 1, q)
                    int rem = trial;
                    int lead = 0;
                    long blkCnt = 1;
                    for (int r = 1; r < numBlocks; r++) blkCnt *= q;
                    while (lead < numBlocks - 1 && rem >= blkCnt)
                    {
                        rem -= (int)blkCnt;
                        lead++;
                        blkCnt /= q;
                    }
                    Array.Clear(cVec, 0, numBlocks);
                    cVec[lead] = 1;
                    int tmp = rem;
                    for (int r = numBlocks - 1; r > lead; r--)
                    {
                        cVec[r] = (byte)(tmp % q);
                        tmp /= q;
                    }
                }
                else
                {
                    bool allZ = true;
                    for (int b = 0; b < numBlocks; b++)
                    {
                        cVec[b] = (byte)rng.Next(q);
                        if (cVec[b] != 0) allZ = false;
                    }
                    if (allZ) cVec[0] = 1;
                }

                // Assemble vZeta
                for (int b = 0; b < numBlocks; b++)
                {
                    byte cb = cVec[b];
                    int m = blockLens[b];
                    int off = blockOffsets[b];
                    if (cb == 0)
                    {
                        Array.Clear(vZeta, off, m);
                    }
                    else
                    {
                        byte[] eb = eigenBlocks[b];
                        for (int j = 0; j < m; j++) vZeta[off + j] = f.Mul[cb * q + eb[j]];
                    }
                }

                if (evalSub.CheckCosetDistance(G2, vZeta, n0, minCosetTarget))
                {
                    // Construct full k x n matrix Gfull = [G2 | 0; vZeta | 1..1]
                    byte[] Gfull = new byte[k * n];
                    for (int r = 0; r < kSub; r++)
                    {
                        for (int c = 0; c < n0; c++) Gfull[r * n + c] = G2[r * n0 + c];
                    }
                    for (int c = 0; c < n0; c++) Gfull[kSub * n + c] = vZeta[c];
                    for (int c = n0; c < n; c++) Gfull[kSub * n + c] = 1;

                    if (f.Rank(Gfull, k, n) == k)
                    {
                        int dExact = evalFull.MinWeightFast(Gfull, n, 1);
                        BoundInfo bi;
                        if (extraBounds.TryGetValue(n, out bi) && dExact > bi.LB && dExact <= bi.UB)
                        {
                            Array.Clear(Hist, 0, n + 1);
                            Hist[dExact] = 1;
                            RecordCandidateHit(f, n, k, dExact, Gfull, Hist, "EigenConstX", extraBounds, ref hitsCount, bestLock);
                            lock (bestLock)
                            {
                                if (dExact > globalBestMinW) { globalBestMinW = dExact; globalBestPenalty = 0; globalBestG = (byte[])Gfull.Clone(); }
                            }
                            return true;
                        }
                    }
                }
            }
            return false;
        }

        private static OrbitTable GetOrBuildOrbitTable(
            GFField f, PolyGF polyGF, int k, long fullMLong, int m, byte lam, byte zeta, bool hasRoot, bool hasTwoRoots, byte zeta2,
            bool hasQuadDiv, byte[] h2Poly, byte[] hPoly,
            ConcurrentDictionary<string, OrbitTable> cache)
        {
            StringBuilder keySb = new StringBuilder();
            keySb.Append(m).Append(':').Append(lam).Append(':').Append(zeta).Append(':');
            if (hasQuadDiv && h2Poly != null)
            {
                keySb.Append("Q:");
                for (int i = 0; i < h2Poly.Length; i++) keySb.Append(h2Poly[i]).Append('.');
                keySb.Append(':');
            }
            else
            {
                keySb.Append(hasTwoRoots ? ("2:" + zeta2) : (hasRoot ? "1" : "0")).Append(':');
            }
            for (int i = 0; i < hPoly.Length; i++) keySb.Append(hPoly[i]).Append(',');
            string key = keySb.ToString();

            OrbitTable existing;
            if (cache.TryGetValue(key, out existing)) return existing;

            int q = f.Q;
            int M = (int)fullMLong;
            int[] offsets = new int[k];
            int total = 0;
            for (int lead = 0; lead < k; lead++)
            {
                offsets[lead] = total;
                int cnt = 1;
                for (int r = lead + 1; r < k; r++) cnt *= q;
                total += cnt;
            }

            // Precompute x * a(x) mod hPoly companion coefficients: hPoly is monic deg k
            byte[] hNeg = new byte[k];
            for (int i = 0; i < k; i++) hNeg[i] = f.Neg[hPoly[i]];

            int k1 = k / 2;
            int k2 = k - k1;
            int sz1 = 1; for (int i = 0; i < k1; i++) sz1 *= q;
            int sz2 = 1; for (int i = 0; i < k2; i++) sz2 *= q;

            bool[] visited = new bool[M];
            List<int> repU1List = new List<int>(M / Math.Max(2, m) + 64);
            List<int> repU2List = new List<int>(M / Math.Max(2, m) + 64);
            List<int> orbSizeList = new List<int>(M / Math.Max(2, m) + 64);
            List<bool> isSubList = new List<bool>(M / Math.Max(2, m) + 64);
            List<byte> repVecList = new List<byte>((M / Math.Max(2, m) + 64) * k);

            byte[] a = new byte[k];
            byte[] nextA = new byte[k];
            int visitedSum = 0;

            for (int lead = 0; lead < k; lead++)
            {
                int cnt = 1;
                for (int r = lead + 1; r < k; r++) cnt *= q;
                int offLead = offsets[lead];
                for (int sub = 0; sub < cnt; sub++)
                {
                    int idx0 = offLead + sub;
                    if (visited[idx0]) continue;

                    Array.Clear(a, 0, k);
                    a[lead] = 1;
                    int tmp = sub;
                    for (int r = k - 1; r > lead; r--)
                    {
                        a[r] = (byte)(tmp % q);
                        tmp /= q;
                    }

                    int u1 = 0, mul1 = 1;
                    for (int r = 0; r < k1; r++) { u1 += a[r] * mul1; mul1 *= q; }
                    int u2 = 0, mul2 = 1;
                    for (int r = k1; r < k; r++) { u2 += a[r] * mul2; mul2 *= q; }
                    repU1List.Add(u1);
                    repU2List.Add(u2);
                    for (int r = 0; r < k; r++) repVecList.Add(a[r]);

                    bool subFlag = false;
                    if (hasQuadDiv && h2Poly != null)
                    {
                        byte[] remH2 = polyGF.Mod(a, h2Poly);
                        subFlag = (remH2.Length == 0);
                    }
                    else if (hasRoot)
                    {
                        byte evalZ = 0;
                        byte zPow = 1;
                        for (int r = 0; r < k; r++)
                        {
                            if (a[r] != 0) evalZ = f.Add[evalZ * q + f.Mul[a[r] * q + zPow]];
                            zPow = f.Mul[zPow * q + zeta];
                        }
                        if (!hasTwoRoots)
                        {
                            subFlag = (evalZ == 0);
                        }
                        else if (evalZ == 0)
                        {
                            byte evalZ2 = 0;
                            byte z2Pow = 1;
                            for (int r = 0; r < k; r++)
                            {
                                if (a[r] != 0) evalZ2 = f.Add[evalZ2 * q + f.Mul[a[r] * q + z2Pow]];
                                z2Pow = f.Mul[z2Pow * q + zeta2];
                            }
                            subFlag = (evalZ2 == 0);
                        }
                    }
                    isSubList.Add(subFlag);

                    // Trace shift orbit a -> x * a mod hPoly
                    int orbSz = 0;
                    for (int step = 0; step <= m; step++)
                    {
                        // Projective index of current a
                        int curLead = 0;
                        while (curLead < k && a[curLead] == 0) curLead++;
                        if (curLead >= k) break;
                        byte invL = f.Inv[a[curLead]];
                        int curIdx = offsets[curLead];
                        int mult = 1;
                        for (int r = k - 1; r > curLead; r--)
                        {
                            curIdx += f.Mul[a[r] * q + invL] * mult;
                            mult *= q;
                        }
                        if (!visited[curIdx])
                        {
                            visited[curIdx] = true;
                            orbSz++;
                        }
                        else
                        {
                            if (step > 0) break;
                        }

                        byte top = a[k - 1];
                        if (top == 0)
                        {
                            for (int r = k - 1; r >= 1; r--) nextA[r] = a[r - 1];
                            nextA[0] = 0;
                        }
                        else
                        {
                            nextA[0] = f.Mul[top * q + hNeg[0]];
                            for (int r = 1; r < k; r++)
                                nextA[r] = f.Add[a[r - 1] * q + f.Mul[top * q + hNeg[r]]];
                        }
                        for (int r = 0; r < k; r++) a[r] = nextA[r];
                    }
                    orbSizeList.Add(orbSz);
                    visitedSum += orbSz;
                }
            }

            if (visitedSum != M)
                throw new InvalidOperationException("Orbit sum mismatch: " + visitedSum + " != " + M);

            OrbitTable tab = new OrbitTable
            {
                Q = q,
                K = k,
                Mfull = M,
                Mlen = m,
                Lam = lam,
                Zeta = zeta,
                Zeta2 = zeta2,
                HasRoot = hasRoot,
                HasTwoRoots = hasTwoRoots,
                HasQuadDiv = hasQuadDiv,
                H2Poly = h2Poly,
                K1 = k1,
                K2 = k2,
                Sz1 = sz1,
                Sz2 = sz2,
                R = orbSizeList.Count,
                OrbitSize = orbSizeList.ToArray(),
                RepVec = repVecList.ToArray(),
                RepU1 = repU1List.ToArray(),
                RepU2 = repU2List.ToArray(),
                IsSub = isSubList.ToArray(),
            };

            if (cache.Count > 96)
            {
                // Keep memory bounded while retaining active tables
                string firstKey = null;
                foreach (string ck in cache.Keys) { firstKey = ck; break; }
                OrbitTable dummy;
                if (firstKey != null) cache.TryRemove(firstKey, out dummy);
            }
            cache.TryAdd(key, tab);
            return tab;
        }

        private static unsafe void ComputeSingleBlockOrbitWeights(
            GFField f, PolyGF polyGF, OrbitTable tab, int m, byte lam, byte[] gPoly, byte[] fPoly,
            byte[] blockMat, byte[] topTab, byte[] botTab, byte[] outBlkW)
        {
            int q = f.Q;
            int k = tab.K;
            int k1 = tab.K1;
            int k2 = tab.K2;
            int sz1 = tab.Sz1;
            int sz2 = tab.Sz2;
            int R = tab.R;

            byte[] xm = BuildXmMinusLam(f, m, lam);
            byte[] pPoly = polyGF.MulMod(gPoly, PolyGF.Trim(fPoly), xm);
            FillConstacyclicBlock(f, polyGF, k, m, lam, pPoly, blockMat, m, 0);

            // Build topTab[u1, 0..m-1] and botTab[u2, 0..m-1] incrementally in base q
            Array.Clear(topTab, 0, m);
            Array.Clear(botTab, 0, m);
            for (int u = 1; u < sz1; u++)
            {
                int p = u;
                int pos = 0;
                while (p % q == 0) { p /= q; pos++; }
                int d = p % q;
                int baseU = u - d * IntPow(q, pos);
                int dst = u * m;
                int bOff = baseU * m;
                int rOff = pos * m;
                for (int j = 0; j < m; j++)
                    topTab[dst + j] = f.Add[topTab[bOff + j] * q + f.Mul[d * q + blockMat[rOff + j]]];
            }
            for (int u = 1; u < sz2; u++)
            {
                int p = u;
                int pos = 0;
                while (p % q == 0) { p /= q; pos++; }
                int d = p % q;
                int baseU = u - d * IntPow(q, pos);
                int dst = u * m;
                int bOff = baseU * m;
                int rOff = (k1 + pos) * m;
                for (int j = 0; j < m; j++)
                    botTab[dst + j] = f.Add[botTab[bOff + j] * q + f.Mul[d * q + blockMat[rOff + j]]];
            }

            fixed (byte* pAdd = f.Add)
            fixed (byte* pTop = topTab)
            fixed (byte* pBot = botTab)
            fixed (int* pU1 = tab.RepU1)
            fixed (int* pU2 = tab.RepU2)
            fixed (byte* pOut = outBlkW)
            {
                for (int r = 0; r < R; r++)
                {
                    byte* tp = pTop + pU1[r] * m;
                    byte* bp = pBot + pU2[r] * m;
                    int w = 0;
                    for (int j = 0; j < m; j++)
                        if (pAdd[tp[j] * q + bp[j]] != 0) w++;
                    pOut[r] = (byte)w;
                }
            }
        }

        private static int IntPow(int b, int e)
        {
            int res = 1;
            for (int i = 0; i < e; i++) res *= b;
            return res;
        }

        private static byte[] BuildOrbitMatrix(GFField f, PolyGF polyGF, int k, int m, byte lam, byte[] gPoly, byte[][] fPolys, int l, int s, byte zeta, bool hasTwoRoots, byte zeta2, bool hasQuadDiv, byte[] h2Poly)
        {
            int n0 = l * m;
            int nFull = n0 + s;
            byte[] G = new byte[k * nFull];
            byte[] xm = BuildXmMinusLam(f, m, lam);
            for (int b = 0; b < l; b++)
            {
                byte[] ab = polyGF.MulMod(gPoly, PolyGF.Trim(fPolys[b]), xm);
                FillConstacyclicBlock(f, polyGF, k, m, lam, ab, G, nFull, b * m);
            }
            if (s > 0)
            {
                if (hasQuadDiv && h2Poly != null && s >= 2 && s <= f.Q + 1)
                {
                    byte[] mds0 = new byte[s];
                    byte[] mds1 = new byte[s];
                    mds0[0] = 1; mds1[0] = 0;
                    mds0[1] = 0; mds1[1] = 1;
                    for (int j = 2; j < s; j++) { mds0[j] = 1; mds1[j] = (byte)(j - 1); }
                    for (int r = 0; r < k; r++)
                    {
                        byte[] xr = new byte[r + 1];
                        xr[r] = 1;
                        byte[] rem = polyGF.Mod(xr, h2Poly);
                        byte alpha = (rem.Length > 0) ? rem[0] : (byte)0;
                        byte beta = (rem.Length > 1) ? rem[1] : (byte)0;
                        for (int j = 0; j < s; j++)
                        {
                            byte t1 = f.Mul[alpha * f.Q + mds0[j]];
                            byte t2 = f.Mul[beta * f.Q + mds1[j]];
                            G[r * nFull + n0 + j] = f.Add[t1 * f.Q + t2];
                        }
                    }
                }
                else if (!hasTwoRoots || s < 2 || s > f.Q + 1)
                {
                    byte zPow = 1;
                    for (int r = 0; r < k; r++)
                    {
                        for (int j = 0; j < s; j++) G[r * nFull + n0 + j] = zPow;
                        zPow = f.Mul[zPow * f.Q + zeta];
                    }
                }
                else
                {
                    byte[] mds0 = new byte[s];
                    byte[] mds1 = new byte[s];
                    mds0[0] = 1; mds1[0] = 0;
                    mds0[1] = 0; mds1[1] = 1;
                    for (int j = 2; j < s; j++) { mds0[j] = 1; mds1[j] = (byte)(j - 1); }
                    byte z1Pow = 1;
                    byte z2Pow = 1;
                    for (int r = 0; r < k; r++)
                    {
                        for (int j = 0; j < s; j++)
                        {
                            byte t1 = f.Mul[z1Pow * f.Q + mds0[j]];
                            byte t2 = f.Mul[z2Pow * f.Q + mds1[j]];
                            G[r * nFull + n0 + j] = f.Add[t1 * f.Q + t2];
                        }
                        z1Pow = f.Mul[z1Pow * f.Q + zeta];
                        z2Pow = f.Mul[z2Pow * f.Q + zeta2];
                    }
                }
            }
            return G;
        }

        private static bool IsMthPowerInGF(GFField f, int m, byte lam)
        {
            for (byte z = 1; z < f.Q; z++)
                if (f.Pow(z, m) == lam) return true;
            return false;
        }

        private static void RunOrbitJointQTOnce(
            GFField f, PolyGF polyGF, ProjectiveSpace pgFull, Evaluator evalFull, Evaluator evalSub,
            Dictionary<long, FactorCacheEntry> entryByMLam, Dictionary<int, List<FactorCacheEntry>> entriesByM,
            ConcurrentDictionary<string, OrbitTable> orbitCache,
            long fullMLong, int n, int k, int dTarget, int preferM, int preferS, bool preferCodim2, bool preferNonPower,
            Dictionary<int, BoundInfo> extraBounds,
            Random rng, int[] Wfull, int[] Hist, List<SeedItem> topSeeds,
            ref int hitsCount, object bestLock,
            ref int globalBestMinW, ref long globalBestPenalty, ref byte[] globalBestG,
            ref int eigenSubBestD, ref int eigenSubHits,
            Stopwatch sw, long stageEndMs, int threads)
        {
            int q = f.Q;

            int mPicked = 0, lPicked = 0, n0Picked = 0, sFocus = -1;
            bool hasRoot = preferNonPower ? (preferCodim2 && rng.Next(100) < 75) : (rng.Next(100) < 72);
            bool focusExactN = (rng.Next(100) < 80);

            if (preferM > 0 && preferS >= 0 && (n - preferS) >= k && (n - preferS) % preferM == 0 && extraBounds.ContainsKey(n) && rng.Next(100) < 88)
            {
                int candL = (n - preferS) / preferM;
                if (preferM <= 245 && fullMLong / preferM <= 165000 && candL >= 2 && candL <= 16)
                {
                    n0Picked = n - preferS;
                    mPicked = preferM;
                    lPicked = candL;
                    sFocus = preferS;
                    hasRoot = (preferS > 0);
                }
            }

            if (mPicked == 0)
            {
                List<int[]> tier1 = new List<int[]>();
                List<int[]> tier2 = new List<int[]>();
                List<int[]> tier3 = new List<int[]>();
                for (int pass = 0; pass < 2 && tier1.Count == 0 && tier2.Count == 0 && tier3.Count == 0; pass++)
                {
                    bool strictN = (pass == 0) && focusExactN;
                    int n0Min = strictN ? (hasRoot ? Math.Max(k, n - 4) : n) : Math.Max(k, n - 4);
                    int n0Max = n;
                    for (int n0 = n0Min; n0 <= n0Max; n0++)
                    {
                        if (strictN)
                        {
                            BoundInfo biExact;
                            if (!extraBounds.TryGetValue(n, out biExact)) continue;
                        }
                        else
                        {
                            bool anyValidS = false;
                            for (int s = 0; s <= (hasRoot ? 4 : 0); s++)
                            {
                                BoundInfo bi;
                                if (extraBounds.TryGetValue(n0 + s, out bi)) { anyValidS = true; break; }
                            }
                            if (!anyValidS) continue;
                        }

                        for (int l = 2; l <= 16; l++)
                        {
                            if (n0 % l != 0) continue;
                            int m = n0 / l;
                            if (m < k || m > 245 || fullMLong / m > 165000) continue;
                            bool capable = false;
                            if (hasRoot && !(preferNonPower && preferCodim2))
                            {
                                for (byte z = 1; z < q; z++)
                                {
                                    byte lamC = f.Pow(z, m);
                                    FactorCacheEntry feC;
                                    if (entryByMLam.TryGetValue(((long)m << 8) | lamC, out feC) && feC.CanMakeDeg.Length > k && feC.CanMakeDeg[k])
                                    {
                                        capable = true; break;
                                    }
                                }
                            }
                            else
                            {
                                List<FactorCacheEntry> mEnts;
                                if (entriesByM.TryGetValue(m, out mEnts))
                                    for (int i = 0; i < mEnts.Count; i++)
                                        if (mEnts[i].CanMakeDeg.Length > k && mEnts[i].CanMakeDeg[k]) { capable = true; break; }
                            }
                            if (capable)
                            {
                                bool isSemisimple = (m % f.P != 0);
                                if (isSemisimple && l >= 3) tier1.Add(new int[] { m, l, n0 });
                                else if (isSemisimple) tier2.Add(new int[] { m, l, n0 });
                                else tier3.Add(new int[] { m, l, n0 });
                            }
                        }
                    }
                }
                List<int[]> configs = (tier1.Count > 0) ? tier1 : ((tier2.Count > 0) ? tier2 : tier3);
                if (configs.Count == 0 && hasRoot)
                {
                    hasRoot = false;
                    for (int n0 = Math.Max(k, n - 3); n0 <= n + 1; n0++)
                    {
                        BoundInfo bi;
                        if (!extraBounds.TryGetValue(n0, out bi)) continue;
                        for (int l = 2; l <= 16; l++)
                        {
                            if (n0 % l != 0) continue;
                            int m = n0 / l;
                            if (m >= k && m <= 245 && fullMLong / m <= 165000)
                            {
                                List<FactorCacheEntry> mEnts;
                                if (entriesByM.TryGetValue(m, out mEnts))
                                {
                                    for (int i = 0; i < mEnts.Count; i++)
                                        if (mEnts[i].CanMakeDeg.Length > k && mEnts[i].CanMakeDeg[k]) { configs.Add(new int[] { m, l, n0 }); break; }
                                }
                            }
                        }
                    }
                }
                if (configs.Count == 0) return;

                int[] picked = configs[rng.Next(configs.Count)];
                mPicked = picked[0];
                lPicked = picked[1];
                n0Picked = picked[2];

                if (focusExactN && (n - n0Picked) >= (hasRoot ? 1 : 0) && (n - n0Picked) <= (hasRoot ? 4 : 0) && extraBounds.ContainsKey(n))
                {
                    sFocus = n - n0Picked;
                }
                else
                {
                    List<int> validSs = new List<int>();
                    for (int s = (hasRoot ? 1 : 0); s <= (hasRoot ? 4 : 0); s++)
                    {
                        BoundInfo bi;
                        if (extraBounds.TryGetValue(n0Picked + s, out bi)) validSs.Add(s);
                    }
                    if (hasRoot && validSs.Count == 0 && extraBounds.ContainsKey(n0Picked)) validSs.Add(0);
                    if (validSs.Count == 0) return;
                    sFocus = validSs[rng.Next(validSs.Count)];
                }
            }
            BoundInfo biFocus = extraBounds[n0Picked + sFocus];
            int dFocusTarget = biFocus.LB + 1;
            bool wantNonPower = preferNonPower || (q >= 3 && rng.Next(100) < 38);
            bool tryCodim2 = hasRoot && (preferCodim2 || (q >= 3 && k >= 5 && sFocus >= 2 && sFocus <= q + 1 && rng.Next(100) < 35));
            bool hasTwoRoots = false;
            bool hasQuadDiv = false;
            byte[] h2Poly = null;

            byte zeta = 1;
            byte zeta2 = 1;
            byte lam = 1;
            ConstaDivisor cd = null;

            if (tryCodim2 && q >= 3 && k >= 5 && sFocus >= 2 && sFocus <= q + 1)
            {
                if (wantNonPower || rng.Next(100) < 60)
                {
                    List<byte> npLams = new List<byte>();
                    List<byte> pLams = new List<byte>();
                    for (byte ll = 1; ll < q; ll++)
                    {
                        if (!IsMthPowerInGF(f, mPicked, ll)) npLams.Add(ll);
                        else pLams.Add(ll);
                    }
                    for (int i = npLams.Count - 1; i > 0; i--) { int j = rng.Next(i + 1); byte t = npLams[i]; npLams[i] = npLams[j]; npLams[j] = t; }
                    for (int i = pLams.Count - 1; i > 0; i--) { int j = rng.Next(i + 1); byte t = pLams[i]; pLams[i] = pLams[j]; pLams[j] = t; }
                    List<byte> orderLams = new List<byte>();
                    orderLams.AddRange(npLams);
                    orderLams.AddRange(pLams);
                    for (int li = 0; li < orderLams.Count && cd == null; li++)
                    {
                        byte candL = orderLams[li];
                        FactorCacheEntry fe;
                        if (!entryByMLam.TryGetValue(((long)mPicked << 8) | candL, out fe)) continue;
                        byte[] h2Tmp;
                        ConstaDivisor trialQ = polyGF.SampleJointWithDeg2Divisor(fe, k, rng, out h2Tmp);
                        if (trialQ != null)
                        {
                            lam = candL;
                            cd = trialQ;
                            h2Poly = h2Tmp;
                            hasQuadDiv = true;
                        }
                    }
                }
                if (cd == null && q >= 4)
                {
                    List<byte> zList = new List<byte>();
                    for (byte z = 1; z < q; z++) zList.Add(z);
                    for (int i = zList.Count - 1; i > 0; i--)
                    {
                        int j = rng.Next(i + 1);
                        byte t = zList[i]; zList[i] = zList[j]; zList[j] = t;
                    }
                    for (int zi = 0; zi < zList.Count && cd == null; zi++)
                    {
                        byte candZ1 = zList[zi];
                        byte candL = f.Pow(candZ1, mPicked);
                        FactorCacheEntry fe;
                        if (!entryByMLam.TryGetValue(((long)mPicked << 8) | candL, out fe)) continue;
                        for (int zj = 0; zj < zList.Count; zj++)
                        {
                            byte candZ2 = zList[zj];
                            if (candZ2 == candZ1 || f.Pow(candZ2, mPicked) != candL) continue;
                            ConstaDivisor trialCd2 = polyGF.SampleJointWithTwoRoots(fe, k, candZ1, candZ2, rng);
                            if (trialCd2 != null)
                            {
                                zeta = candZ1;
                                zeta2 = candZ2;
                                lam = candL;
                                cd = trialCd2;
                                hasTwoRoots = true;
                                break;
                            }
                        }
                    }
                }
            }
            if (hasRoot && cd == null)
            {
                List<byte> zList = new List<byte>();
                for (byte z = 1; z < q; z++) zList.Add(z);
                for (int i = zList.Count - 1; i > 0; i--)
                {
                    int j = rng.Next(i + 1);
                    byte t = zList[i]; zList[i] = zList[j]; zList[j] = t;
                }
                for (int zi = 0; zi < zList.Count; zi++)
                {
                    byte candZ = zList[zi];
                    byte candL = f.Pow(candZ, mPicked);
                    FactorCacheEntry fe;
                    if (!entryByMLam.TryGetValue(((long)mPicked << 8) | candL, out fe)) continue;
                    ConstaDivisor trialCd = polyGF.SampleJointWithRoot(fe, k, candZ, rng);
                    if (trialCd != null)
                    {
                        zeta = candZ;
                        lam = candL;
                        cd = trialCd;
                        break;
                    }
                }
                if (cd == null) hasRoot = false;
            }
            if (!hasRoot && cd == null)
            {
                List<FactorCacheEntry> mEnts;
                if (!entriesByM.TryGetValue(mPicked, out mEnts)) return;
                List<FactorCacheEntry> npCaps = new List<FactorCacheEntry>();
                List<FactorCacheEntry> caps = new List<FactorCacheEntry>();
                for (int i = 0; i < mEnts.Count; i++)
                {
                    if (mEnts[i].CanMakeDeg.Length > k && mEnts[i].CanMakeDeg[k])
                    {
                        caps.Add(mEnts[i]);
                        if (!IsMthPowerInGF(f, mPicked, mEnts[i].Lam)) npCaps.Add(mEnts[i]);
                    }
                }
                if (caps.Count == 0) return;
                FactorCacheEntry fe = (wantNonPower && npCaps.Count > 0) ? npCaps[rng.Next(npCaps.Count)] : caps[rng.Next(caps.Count)];
                cd = polyGF.SampleDivisorOfDeg(fe, k, rng);
                if (cd != null) lam = cd.Lam;
            }
            if (cd == null) return;

            bool subOnlyMode = hasRoot && !hasTwoRoots && !hasQuadDiv && (sFocus >= 1) && (rng.Next(2) == 0);
            int tailGain = (hasTwoRoots || hasQuadDiv) ? Math.Max(0, sFocus - 1) : sFocus;
            OrbitTable tab = GetOrBuildOrbitTable(f, polyGF, k, fullMLong, mPicked, lam, zeta, hasRoot, hasTwoRoots, zeta2, hasQuadDiv, h2Poly, cd.H, orbitCache);
            int R = tab.R;

            byte[] blockMat = new byte[k * mPicked];
            byte[] topTab = new byte[tab.Sz1 * mPicked];
            byte[] botTab = new byte[tab.Sz2 * mPicked];
            byte[] blkW = new byte[lPicked * R];
            byte[] candBlkW = new byte[R];
            byte[] tmpRow = new byte[R];
            int[] totW = new int[R];
            int[] candTotW = new int[R];
            byte[] trialF = new byte[k];

            // Sequential greedy block-by-block initialization
            byte[][] fPolys = new byte[lPicked][];
            for (int b = 0; b < lPicked; b++) fPolys[b] = new byte[k];
            if (hasRoot && lPicked >= 3 && rng.Next(4) == 0)
            {
                fPolys[0][0] = f.Neg[zeta];
                fPolys[0][1] = 1;
            }
            else
            {
                fPolys[0][0] = 1;
            }
            ComputeSingleBlockOrbitWeights(f, polyGF, tab, mPicked, lam, cd.G, fPolys[0], blockMat, topTab, botTab, tmpRow);
            Buffer.BlockCopy(tmpRow, 0, blkW, 0, R);
            for (int r = 0; r < R; r++) totW[r] = tmpRow[r];

            for (int b = 1; b < lPicked; b++)
            {
                int bestInitD = -1;
                long bestInitCnt = long.MaxValue;
                byte[] bestInitF = new byte[k];
                byte[] bestInitBlkW = new byte[R];

                for (int cand = 0; cand < 16; cand++)
                {
                    for (int c = 0; c < k; c++) trialF[c] = (byte)rng.Next(q);
                    if (PolyGF.Trim(trialF).Length == 0) trialF[rng.Next(k)] = 1;
                    ComputeSingleBlockOrbitWeights(f, polyGF, tab, mPicked, lam, cd.G, trialF, blockMat, topTab, botTab, candBlkW);

                    int pMin = int.MaxValue;
                    for (int r = 0; r < R; r++)
                    {
                        if (subOnlyMode && !tab.IsSub[r]) continue;
                        int nw = totW[r] + candBlkW[r];
                        int ew = (!subOnlyMode && hasRoot && !tab.IsSub[r]) ? (nw + tailGain) : nw;
                        if (ew < pMin) pMin = ew;
                    }
                    long pCnt = 0;
                    for (int r = 0; r < R; r++)
                    {
                        if (subOnlyMode && !tab.IsSub[r]) continue;
                        int nw = totW[r] + candBlkW[r];
                        int ew = (!subOnlyMode && hasRoot && !tab.IsSub[r]) ? (nw + tailGain) : nw;
                        if (ew <= pMin + 1) pCnt += (ew == pMin) ? 100L : 1L;
                    }
                    if (pMin > bestInitD || (pMin == bestInitD && pCnt < bestInitCnt))
                    {
                        bestInitD = pMin;
                        bestInitCnt = pCnt;
                        Buffer.BlockCopy(trialF, 0, bestInitF, 0, k);
                        Buffer.BlockCopy(candBlkW, 0, bestInitBlkW, 0, R);
                    }
                }
                Buffer.BlockCopy(bestInitF, 0, fPolys[b], 0, k);
                Buffer.BlockCopy(bestInitBlkW, 0, blkW, b * R, R);
                for (int r = 0; r < R; r++) totW[r] += bestInitBlkW[r];
            }

            int minSub = int.MaxValue;
            int minCos = int.MaxValue;
            long curPen = 0;
            for (int r = 0; r < R; r++)
            {
                int w = totW[r];
                if (tab.IsSub[r])
                {
                    if (w < minSub) minSub = w;
                    if (w < dFocusTarget) { long g = dFocusTarget - w; curPen += g * g * 200L; }
                    else if (w == dFocusTarget) curPen += 1L;
                }
                else
                {
                    if (w < minCos) minCos = w;
                    if (!subOnlyMode)
                    {
                        int ew = w + tailGain;
                        if (ew < dFocusTarget) { long g = dFocusTarget - ew; curPen += g * g * 200L; }
                        else if (ew == dFocusTarget) curPen += 1L;
                    }
                }
            }
            int curEffD = subOnlyMode ? minSub : (hasRoot ? Math.Min(minSub, minCos + tailGain) : minCos);
            int bestRunEffD = curEffD;
            long bestRunPen = curPen;
            byte[][] bestFPolys = new byte[lPicked][];
            for (int b = 0; b < lPicked; b++) bestFPolys[b] = (byte[])fPolys[b].Clone();

            if (hasRoot && minSub > 0 && minSub > eigenSubBestD)
            {
                lock (bestLock) { if (minSub > eigenSubBestD) eigenSubBestD = minSub; }
            }

            OrbitCheckAndRecord(f, polyGF, pgFull, evalFull, tab, cd, fPolys, lPicked, mPicked, n0Picked,
                totW, minSub, minCos, hasRoot, hasTwoRoots, zeta, zeta2, hasQuadDiv, h2Poly, lam, n, Wfull, Hist, extraBounds,
                ref hitsCount, bestLock, ref globalBestMinW, ref globalBestPenalty, ref globalBestG,
                ref eigenSubHits, sw, stageEndMs, threads, fullMLong);

            if (pgFull != null && n0Picked + sFocus == n)
            {
                int actualAtN = hasRoot ? Math.Min(minSub, minCos + tailGain) : minCos;
                if (actualAtN >= dTarget - 2 && (sFocus == 0 || minSub > 0))
                {
                    byte[] Gseed0 = BuildOrbitMatrix(f, polyGF, k, mPicked, lam, cd.G, fPolys, lPicked, sFocus, zeta, hasTwoRoots, zeta2, hasQuadDiv, h2Poly);
                    if (f.Rank(Gseed0, k, n) == k)
                        OfferSeed(Gseed0, actualAtN, curPen, dTarget, topSeeds, bestLock, ref globalBestMinW, ref globalBestPenalty, ref globalBestG);
                }
            }

            List<int> watch = new List<int>(96);
            for (int r = 0; r < R; r++)
            {
                if (subOnlyMode && !tab.IsSub[r]) continue;
                int ew = (!subOnlyMode && hasRoot && !tab.IsSub[r]) ? (totW[r] + tailGain) : totW[r];
                if (ew <= curEffD + 2 && watch.Count < 64) watch.Add(r);
            }
            if (watch.Count == 0)
            {
                for (int r = 0; r < R && watch.Count < 64; r++)
                    if (!subOnlyMode || tab.IsSub[r]) watch.Add(r);
            }

            int maxTabuIters = (R <= 8000) ? 850 : (R <= 30000 ? 480 : (R <= 90000 ? 260 : 140));
            int[,] tabuUntil = new int[lPicked, k];
            int noImp = 0;
            byte[] xm = BuildXmMinusLam(f, mPicked, lam);
            byte[] pTrialPoly;

            int[] candB = new int[64];
            int[] candC = new int[64];
            byte[][] candFullF = new byte[64][];
            for (int ci = 0; ci < 64; ci++) candFullF[ci] = new byte[k];
            long[] candWatchPen = new long[64];
            int[] candWatchMin = new int[64];
            byte[] finBlkW = new byte[R];

            for (int iter = 1; iter <= maxTabuIters && sw.ElapsedMilliseconds < stageEndMs; iter++)
            {
                if (watch.Count == 0)
                {
                    for (int r = 0; r < R; r++)
                    {
                        if (subOnlyMode && !tab.IsSub[r]) continue;
                        int ew = (!subOnlyMode && hasRoot && !tab.IsSub[r]) ? (totW[r] + tailGain) : totW[r];
                        if (ew <= curEffD + 3 && watch.Count < 64) watch.Add(r);
                    }
                    if (watch.Count == 0)
                    {
                        for (int r = 0; r < R && watch.Count < 64; r++)
                            if (!subOnlyMode || tab.IsSub[r]) watch.Add(r);
                    }
                }

                int candCnt = 0;
                int wN = watch.Count;
                for (int tTry = 0; tTry < 80 && candCnt < 64; tTry++)
                {
                    int b = (lPicked > 1 && rng.Next(100) < 88) ? rng.Next(1, lPicked) : 0;
                    int c = -1;
                    Buffer.BlockCopy(fPolys[b], 0, trialF, 0, k);
                    if (rng.Next(4) == 0)
                    {
                        for (int jj = 0; jj < k; jj++) trialF[jj] = (byte)rng.Next(q);
                        if (PolyGF.Trim(trialF).Length == 0) trialF[rng.Next(k)] = 1;
                    }
                    else
                    {
                        c = rng.Next(k);
                        byte oldV = trialF[c];
                        trialF[c] = (byte)((oldV + 1 + rng.Next(q - 1)) % q);
                        if (PolyGF.Trim(trialF).Length == 0) continue;
                    }

                    pTrialPoly = polyGF.MulMod(cd.G, PolyGF.Trim(trialF), xm);
                    FillConstacyclicBlock(f, polyGF, k, mPicked, lam, pTrialPoly, blockMat, mPicked, 0);

                    int wMin = int.MaxValue;
                    long wPen = 0;
                    int bOffW = b * R;
                    for (int wi = 0; wi < wN; wi++)
                    {
                        int r = watch[wi];
                        int rOff = r * k;
                        int newBw = 0;
                        for (int j = 0; j < mPicked; j++)
                        {
                            byte acc = 0;
                            for (int rr = 0; rr < k; rr++)
                            {
                                byte ur = tab.RepVec[rOff + rr];
                                if (ur != 0)
                                    acc = f.Add[acc * q + f.Mul[ur * q + blockMat[rr * mPicked + j]]];
                            }
                            if (acc != 0) newBw++;
                        }
                        int nw = totW[r] - blkW[bOffW + r] + newBw;
                        int ew = (!subOnlyMode && hasRoot && !tab.IsSub[r]) ? (nw + tailGain) : nw;
                        if (ew < wMin) wMin = ew;
                        if (ew < dFocusTarget) { long g = dFocusTarget - ew; wPen += g * g * 200L; }
                        else if (ew == dFocusTarget) wPen += 1L;
                    }

                    bool isTabu = (c >= 0) && (tabuUntil[b, c] > iter);
                    if (isTabu && wMin <= bestRunEffD) continue;

                    candB[candCnt] = b;
                    candC[candCnt] = c;
                    Buffer.BlockCopy(trialF, 0, candFullF[candCnt], 0, k);
                    candWatchMin[candCnt] = wMin;
                    candWatchPen[candCnt] = wPen;
                    candCnt++;
                }

                if (candCnt == 0) continue;

                int[] ord = new int[candCnt];
                for (int i = 0; i < candCnt; i++) ord[i] = i;
                Array.Sort(ord, delegate(int x, int y)
                {
                    if (candWatchMin[x] != candWatchMin[y]) return candWatchMin[y].CompareTo(candWatchMin[x]);
                    return candWatchPen[x].CompareTo(candWatchPen[y]);
                });

                int bestIdx = -1;
                int bestNewEffD = -1;
                int bestNewMinSub = 0;
                int bestNewMinCos = 0;
                long bestNewPen = long.MaxValue;

                int topFin = (R <= 25000) ? Math.Min(2, candCnt) : 1;
                for (int fi = 0; fi < topFin; fi++)
                {
                    int ci = ord[fi];
                    int b = candB[ci];
                    Buffer.BlockCopy(candFullF[ci], 0, trialF, 0, k);
                    byte[] targetOut = (fi == 0) ? candBlkW : tmpRow;
                    ComputeSingleBlockOrbitWeights(f, polyGF, tab, mPicked, lam, cd.G, trialF, blockMat, topTab, botTab, targetOut);

                    int nMinSub = int.MaxValue;
                    int nMinCos = int.MaxValue;
                    long nPen = 0;
                    int bOff = b * R;
                    for (int r = 0; r < R; r++)
                    {
                        int nw = totW[r] - blkW[bOff + r] + targetOut[r];
                        if (tab.IsSub[r])
                        {
                            if (nw < nMinSub) nMinSub = nw;
                            if (nw < dFocusTarget) { long g = dFocusTarget - nw; nPen += g * g * 200L; }
                            else if (nw == dFocusTarget) nPen += 1L;
                        }
                        else
                        {
                            if (nw < nMinCos) nMinCos = nw;
                            if (!subOnlyMode)
                            {
                                int ew = nw + tailGain;
                                if (ew < dFocusTarget) { long g = dFocusTarget - ew; nPen += g * g * 200L; }
                                else if (ew == dFocusTarget) nPen += 1L;
                            }
                        }
                    }
                    if (hasRoot && nMinSub == 0) continue;
                    int nEffD = subOnlyMode ? nMinSub : (hasRoot ? Math.Min(nMinSub, nMinCos + tailGain) : nMinCos);
                    if (nEffD == 0) continue;

                    if (bestIdx < 0 || nEffD > bestNewEffD || (nEffD == bestNewEffD && nPen < bestNewPen))
                    {
                        bestIdx = ci;
                        bestNewEffD = nEffD;
                        bestNewMinSub = nMinSub;
                        bestNewMinCos = nMinCos;
                        bestNewPen = nPen;
                        Buffer.BlockCopy(targetOut, 0, finBlkW, 0, R);
                    }
                }

                if (bestIdx >= 0)
                {
                    int bWin = candB[bestIdx];
                    int cWin = candC[bestIdx];
                    Buffer.BlockCopy(candFullF[bestIdx], 0, fPolys[bWin], 0, k);
                    int bOffW = bWin * R;
                    for (int r = 0; r < R; r++)
                    {
                        totW[r] = totW[r] - blkW[bOffW + r] + finBlkW[r];
                        blkW[bOffW + r] = finBlkW[r];
                    }
                    curEffD = bestNewEffD;
                    curPen = bestNewPen;
                    minSub = bestNewMinSub;
                    minCos = bestNewMinCos;
                    if (cWin >= 0) tabuUntil[bWin, cWin] = iter + rng.Next(7, 15);

                    watch.Clear();
                    for (int r = 0; r < R; r++)
                    {
                        if (subOnlyMode && !tab.IsSub[r]) continue;
                        int ew = (!subOnlyMode && hasRoot && !tab.IsSub[r]) ? (totW[r] + tailGain) : totW[r];
                        if (ew <= curEffD + 2 && watch.Count < 64) watch.Add(r);
                    }

                    bool isNewBest = (curEffD > bestRunEffD) || (curEffD == bestRunEffD && curPen < bestRunPen);
                    if (isNewBest)
                    {
                        bestRunEffD = curEffD;
                        bestRunPen = curPen;
                        for (int b = 0; b < lPicked; b++) Buffer.BlockCopy(fPolys[b], 0, bestFPolys[b], 0, k);
                        noImp = 0;

                        if (hasRoot && minSub > 0 && minSub > eigenSubBestD)
                        {
                            lock (bestLock) { if (minSub > eigenSubBestD) eigenSubBestD = minSub; }
                        }

                        OrbitCheckAndRecord(f, polyGF, pgFull, evalFull, tab, cd, fPolys, lPicked, mPicked, n0Picked,
                            totW, minSub, minCos, hasRoot, hasTwoRoots, zeta, zeta2, hasQuadDiv, h2Poly, lam, n, Wfull, Hist, extraBounds,
                            ref hitsCount, bestLock, ref globalBestMinW, ref globalBestPenalty, ref globalBestG,
                            ref eigenSubHits, sw, stageEndMs, threads, fullMLong);

                        if (pgFull != null && n0Picked + sFocus == n)
                        {
                            int actualAtN = hasRoot ? Math.Min(minSub, minCos + tailGain) : minCos;
                            if (actualAtN >= dTarget - 2 && (sFocus == 0 || minSub > 0))
                            {
                                byte[] Gseed = BuildOrbitMatrix(f, polyGF, k, mPicked, lam, cd.G, fPolys, lPicked, sFocus, zeta, hasTwoRoots, zeta2, hasQuadDiv, h2Poly);
                                if (f.Rank(Gseed, k, n) == k)
                                    OfferSeed(Gseed, actualAtN, curPen, dTarget, topSeeds, bestLock, ref globalBestMinW, ref globalBestPenalty, ref globalBestG);
                            }
                        }
                    }
                    else
                    {
                        noImp++;
                    }
                }
                else
                {
                    noImp++;
                }

                if (noImp >= 65)
                {
                    noImp = 0;
                    for (int b = 0; b < lPicked; b++) Buffer.BlockCopy(bestFPolys[b], 0, fPolys[b], 0, k);
                    for (int kick = 0; kick < 3; kick++)
                    {
                        int kb = (lPicked > 1 && rng.Next(100) < 85) ? rng.Next(1, lPicked) : 0;
                        int kc = rng.Next(k);
                        fPolys[kb][kc] = (byte)((fPolys[kb][kc] + 1 + rng.Next(q - 1)) % q);
                        if (PolyGF.Trim(fPolys[kb]).Length == 0) fPolys[kb][0] = 1;
                        tabuUntil[kb, kc] = iter + 10;
                    }
                    Array.Clear(totW, 0, R);
                    for (int b = 0; b < lPicked; b++)
                    {
                        ComputeSingleBlockOrbitWeights(f, polyGF, tab, mPicked, lam, cd.G, fPolys[b], blockMat, topTab, botTab, tmpRow);
                        Buffer.BlockCopy(tmpRow, 0, blkW, b * R, R);
                        for (int r = 0; r < R; r++) totW[r] += tmpRow[r];
                    }
                    minSub = int.MaxValue; minCos = int.MaxValue; curPen = 0;
                    watch.Clear();
                    for (int r = 0; r < R; r++)
                    {
                        int w = totW[r];
                        if (tab.IsSub[r])
                        {
                            if (w < minSub) minSub = w;
                            if (w < dFocusTarget) { long g = dFocusTarget - w; curPen += g * g * 200L; }
                            else if (w == dFocusTarget) curPen += 1L;
                        }
                        else
                        {
                            if (w < minCos) minCos = w;
                            if (!subOnlyMode)
                            {
                                int ew = w + tailGain;
                                if (ew < dFocusTarget) { long g = dFocusTarget - ew; curPen += g * g * 200L; }
                                else if (ew == dFocusTarget) curPen += 1L;
                            }
                        }
                    }
                    curEffD = subOnlyMode ? minSub : (hasRoot ? Math.Min(minSub, minCos + tailGain) : minCos);
                    for (int r = 0; r < R; r++)
                    {
                        if (subOnlyMode && !tab.IsSub[r]) continue;
                        int ew = (!subOnlyMode && hasRoot && !tab.IsSub[r]) ? (totW[r] + tailGain) : totW[r];
                        if (ew <= curEffD + 2 && watch.Count < 64) watch.Add(r);
                    }
                }
            }
        }

        private static void OrbitCheckAndRecord(
            GFField f, PolyGF polyGF, ProjectiveSpace pgFull, Evaluator evalFull, OrbitTable tab, ConstaDivisor cd,
            byte[][] fPolys, int l, int m, int n0, int[] totW, int minSub, int minCos, bool hasRoot, bool hasTwoRoots, byte zeta, byte zeta2,
            bool hasQuadDiv, byte[] h2Poly, byte lam,
            int nTargetArg, int[] Wfull, int[] Hist, Dictionary<int, BoundInfo> extraBounds,
            ref int hitsCount, object bestLock, ref int globalBestMinW, ref long globalBestPenalty, ref byte[] globalBestG,
            ref int eigenSubHits, Stopwatch sw, long stageEndMs, int threads, long fullMLong)
        {
            int k = tab.K;
            int R = tab.R;
            int q = f.Q;

            bool codim2Mode = hasTwoRoots || hasQuadDiv;
            int sMin = codim2Mode ? 2 : 0;
            int sMax = codim2Mode ? Math.Min(5, q + 1) : (hasRoot ? 4 : 0);
            for (int s = sMin; s <= sMax; s++)
            {
                if (hasRoot && s > 0 && minSub == 0) continue;
                int nFull = n0 + s;
                BoundInfo bi;
                if (!extraBounds.TryGetValue(nFull, out bi)) continue;
                int tailG = codim2Mode ? (s - 1) : s;
                int dEst = hasRoot ? Math.Min(minSub, minCos + tailG) : minCos;
                if (dEst == 0) continue;
                if (dEst > globalBestMinW && nFull == nTargetArg)
                {
                    lock (bestLock) { if (dEst > globalBestMinW) globalBestMinW = dEst; }
                }

                bool shouldEval = codim2Mode ? (dEst >= bi.LB && dEst <= bi.UB) : (dEst > bi.LB && dEst <= bi.UB);
                if (shouldEval)
                {
                    byte[] Gfull = BuildOrbitMatrix(f, polyGF, k, m, lam, cd.G, fPolys, l, s, zeta, hasTwoRoots, zeta2, hasQuadDiv, h2Poly);
                    if (f.Rank(Gfull, k, nFull) == k)
                    {
                        int dExact = evalFull.MinWeightFast(Gfull, nFull, 1);
                        if (dExact < dEst || (!codim2Mode && dExact != dEst))
                            Console.WriteLine(string.Format("  [WARN] dExact={0} != dEst={1} at nFull={2} s={3}", dExact, dEst, nFull, s));
                        if (dExact > bi.LB && dExact <= bi.UB)
                        {
                            int[] hLoc = new int[nFull + 1];
                            long projMin = 0;
                            for (int r = 0; r < R; r++)
                            {
                                int ew = (hasRoot && !tab.IsSub[r]) ? (totW[r] + tailG) : totW[r];
                                if (ew == dExact) projMin += tab.OrbitSize[r];
                            }
                            hLoc[dExact] = (projMin > 0 && projMin < int.MaxValue) ? (int)projMin : 1;
                            string mName = hasQuadDiv ? "OrbitQuadMDS2" : (hasTwoRoots ? "OrbitJointMDS2" : (hasRoot ? "OrbitJointQT" : "OrbitQT"));
                            RecordCandidateHit(f, nFull, k, dExact, Gfull, hLoc, mName, extraBounds, ref hitsCount, bestLock);
                            lock (bestLock)
                            {
                                if (dExact > globalBestMinW) { globalBestMinW = dExact; globalBestPenalty = 0; globalBestG = (byte[])Gfull.Clone(); }
                            }
                        }
                        else if (dExact == bi.LB && fullMLong <= 3000000)
                        {
                            long projMin = 0;
                            for (int r = 0; r < R; r++)
                            {
                                int ew = (hasRoot && !tab.IsSub[r]) ? (totW[r] + tailG) : totW[r];
                                if (ew == dExact) projMin += tab.OrbitSize[r];
                            }
                            if (projMin >= 1 && projMin <= 1000)
                            {
                                TryBitsetKohnert(f, evalFull, Gfull, nFull, k, dExact, fullMLong, extraBounds, threads, ref hitsCount, bestLock, sw, stageEndMs);
                            }
                        }
                    }
                }
                else if (!codim2Mode && dEst == bi.LB && s <= 4 && fullMLong <= 3000000)
                {
                    long projMin = 0;
                    for (int r = 0; r < R; r++)
                    {
                        int ew = (hasRoot && !tab.IsSub[r]) ? (totW[r] + s) : totW[r];
                        if (ew == dEst) projMin += tab.OrbitSize[r];
                    }
                    if (projMin >= 1 && projMin <= 1000)
                    {
                        bool tryAny = false;
                        for (int dl = 1; dl <= 3; dl++)
                        {
                            BoundInfo biE;
                            if (extraBounds.TryGetValue(nFull + dl, out biE) && dEst + Math.Min(dl, 3) > biE.LB) { tryAny = true; break; }
                        }
                        if (tryAny)
                        {
                            byte[] Gbase = BuildOrbitMatrix(f, polyGF, k, m, lam, cd.G, fPolys, l, s, zeta, false, 1, false, null);
                            if (f.Rank(Gbase, k, nFull) == k)
                            {
                                TryBitsetKohnert(f, evalFull, Gbase, nFull, k, dEst, fullMLong, extraBounds, threads, ref hitsCount, bestLock, sw, stageEndMs);
                            }
                        }
                    }
                }
            }

            if (hasRoot && !codim2Mode && minSub > 0)
            {
                bool anyWorth = false;
                for (int s = 1; s <= 4; s++)
                {
                    BoundInfo bi;
                    if (extraBounds.TryGetValue(n0 + s, out bi) && minSub > bi.LB) { anyWorth = true; break; }
                }
                if (anyWorth)
                {
                    Interlocked.Increment(ref eigenSubHits);
                    int kSub = k - 1;
                    byte[] G0 = new byte[kSub * n0];
                    byte[] xm = BuildXmMinusLam(f, m, lam);
                    byte[] xMinusZ = new byte[] { f.Neg[zeta], 1 };
                    for (int b = 0; b < l; b++)
                    {
                        byte[] p0 = polyGF.MulMod(polyGF.MulMod(cd.G, PolyGF.Trim(fPolys[b]), xm), xMinusZ, xm);
                        FillConstacyclicBlock(f, polyGF, kSub, m, lam, p0, G0, n0, b * m);
                    }
                    if (f.Rank(G0, kSub, n0) == kSub)
                    {
                        byte[] Gfull0 = BuildOrbitMatrix(f, polyGF, k, m, lam, cd.G, fPolys, l, 0, zeta, false, 1, false, null);
                        bool fastHit = ScanEigenCosetsOrbitFast(
                            f, polyGF, evalFull, tab, G0, Gfull0, n0, k, l, m, lam, zeta,
                            minSub, extraBounds, Hist, ref hitsCount, bestLock,
                            ref globalBestMinW, ref globalBestPenalty, ref globalBestG,
                            sw, stageEndMs, threads, fullMLong);

                        if (!fastHit && sw.ElapsedMilliseconds < stageEndMs && f.Pow(zeta, m) != lam)
                        {
                            Evaluator evalSubLoc = new Evaluator(f, kSub);
                            int[] bLens = new int[l];
                            int[] bOffs = new int[l];
                            for (int b = 0; b < l; b++) { bLens[b] = m; bOffs[b] = b * m; }
                            for (int s = 1; s <= 4 && sw.ElapsedMilliseconds < stageEndMs; s++)
                            {
                                BoundInfo bi;
                                if (!extraBounds.TryGetValue(n0 + s, out bi) || minSub <= bi.LB) continue;
                                Random locRng = new Random(n0 * 31 + s * 7 + minSub);
                                if (ScanEigenCosets(f, evalSubLoc, evalFull, G0, n0, n0 + s, k, s, zeta, bLens, bOffs,
                                    bi.LB + 1, extraBounds, locRng, Hist, ref hitsCount, bestLock,
                                    ref globalBestMinW, ref globalBestPenalty, ref globalBestG, sw, stageEndMs))
                                    break;
                            }
                        }

                        if (!fastHit && hitsCount == 0 && sw.ElapsedMilliseconds < stageEndMs && kSub <= 17)
                        {
                            long qkSub = 1;
                            for (int rr = 0; rr < kSub; rr++) { qkSub *= q; if (qkSub > 65536) break; }
                            if (qkSub <= 65536)
                            {
                                bool highMarg = false;
                                for (int s = 1; s <= 4; s++)
                                {
                                    BoundInfo bi;
                                    if (extraBounds.TryGetValue(n0 + s, out bi) && minSub >= bi.LB + 2) { highMarg = true; break; }
                                }
                                if (highMarg && Interlocked.Increment(ref s_cosetSaGate) <= 3)
                                {
                                    long saDeadline = Math.Min(stageEndMs, sw.ElapsedMilliseconds + 1800L);
                                    RunDeepHoleCosetSA(f, evalFull, G0, n0, kSub, minSub, (int)qkSub, extraBounds,
                                        ref hitsCount, bestLock, Math.Max(1, threads / 2), sw, saDeadline);
                                }
                            }
                        }
                    }
                }
            }
        }

        private static bool ScanEigenCosetsOrbitFast(
            GFField f, PolyGF polyGF, Evaluator evalFull, OrbitTable tab,
            byte[] G0, byte[] Gfull0, int n0, int k, int l, int m, byte lam, byte zeta,
            int minSub, Dictionary<int, BoundInfo> extraBounds, int[] Hist,
            ref int hitsCount, object bestLock,
            ref int globalBestMinW, ref long globalBestPenalty, ref byte[] globalBestG,
            Stopwatch sw, long stageEndMs, int threads, long fullMLong)
        {
            if (f.Pow(zeta, m) != lam) return false;

            int minNeedCos = int.MaxValue;
            for (int s = 1; s <= 4; s++)
            {
                BoundInfo bi;
                if (extraBounds.TryGetValue(n0 + s, out bi) && minSub > bi.LB)
                {
                    int need = bi.LB + 1 - s;
                    if (need < minNeedCos) minNeedCos = need;
                }
            }
            if (minNeedCos == int.MaxValue) return false;
            if (minNeedCos < 1) minNeedCos = 1;

            int R = tab.R;
            int subCnt = 0;
            for (int r = 0; r < R; r++) if (tab.IsSub[r]) subCnt++;
            if (subCnt == 0) return false;

            int[] subOrbs = new int[subCnt];
            int sp = 0;
            for (int r = 0; r < R; r++) if (tab.IsSub[r]) subOrbs[sp++] = r;

            int q = f.Q;
            int qm1 = q - 1;
            int Nrep = subCnt * qm1;
            if ((long)l * q * Nrep > 24000000L) return false;

            byte[] eb = new byte[m];
            byte cur = 1;
            for (int col = m - 1; col >= 0; col--)
            {
                eb[col] = cur;
                cur = f.Mul[cur * q + zeta];
            }

            byte[] cosBlk = new byte[l * q * Nrep];
            byte[] wb = new byte[m];
            for (int b = 0; b < l; b++)
            {
                int bColOff = b * m;
                for (int si = 0; si < subCnt; si++)
                {
                    int rOff = subOrbs[si] * k;
                    int w0 = 0;
                    for (int j = 0; j < m; j++)
                    {
                        byte acc = 0;
                        for (int rr = 0; rr < k; rr++)
                        {
                            byte ur = tab.RepVec[rOff + rr];
                            if (ur != 0)
                                acc = f.Add[acc * q + f.Mul[ur * q + Gfull0[rr * n0 + bColOff + j]]];
                        }
                        wb[j] = acc;
                        if (acc != 0) w0++;
                    }
                    for (int alpha = 1; alpha < q; alpha++)
                    {
                        int idx = si * qm1 + (alpha - 1);
                        cosBlk[(b * q + 0) * Nrep + idx] = (byte)w0;
                        for (int cb = 1; cb < q; cb++)
                        {
                            int cnt = 0;
                            int cbBase = cb * q;
                            int aBase = alpha * q;
                            for (int j = 0; j < m; j++)
                            {
                                byte tA = f.Mul[aBase + wb[j]];
                                byte tB = f.Mul[cbBase + eb[j]];
                                if (f.Add[tA * q + tB] != 0) cnt++;
                            }
                            cosBlk[(b * q + cb) * Nrep + idx] = (byte)cnt;
                        }
                    }
                }
            }

            long totalProj = 0;
            long powQ = 1;
            for (int b = 0; b < l; b++)
            {
                totalProj += powQ;
                if (totalProj > 100000L) break;
                powQ *= q;
            }
            int maxScan = (totalProj <= 90000L) ? (int)totalProj : 50000;

            int[] failRing = new int[16];
            for (int i = 0; i < 16; i++) failRing[i] = (i * 997) % Nrep;
            int ringPtr = 0;

            byte[] cVec = new byte[l];
            int[] bBase = new int[l];
            Random locRng = new Random(n0 * 10007 ^ minSub * 31 ^ zeta);

            for (int trial = 0; trial < maxScan; trial++)
            {
                if ((trial & 255) == 0 && sw.ElapsedMilliseconds >= stageEndMs) break;

                if (totalProj <= 90000L)
                {
                    long rem = trial;
                    int lead = 0;
                    long blkCnt = 1;
                    for (int r = 1; r < l; r++) blkCnt *= q;
                    while (lead < l - 1 && rem >= blkCnt)
                    {
                        rem -= blkCnt;
                        lead++;
                        blkCnt /= q;
                    }
                    Array.Clear(cVec, 0, l);
                    cVec[lead] = 1;
                    long tmp = rem;
                    for (int r = l - 1; r > lead; r--)
                    {
                        cVec[r] = (byte)(tmp % q);
                        tmp /= q;
                    }
                }
                else
                {
                    bool allZ = true;
                    for (int b = 0; b < l; b++)
                    {
                        cVec[b] = (byte)locRng.Next(q);
                        if (cVec[b] != 0) allZ = false;
                    }
                    if (allZ) cVec[0] = 1;
                }

                int nzB = 0;
                for (int b = 0; b < l; b++)
                {
                    if (cVec[b] != 0) nzB++;
                    bBase[b] = (b * q + cVec[b]) * Nrep;
                }
                if (nzB * m < minNeedCos) continue;

                bool failed = false;
                for (int fi = 0; fi < 16; fi++)
                {
                    int fr = failRing[fi];
                    int sW = 0;
                    for (int b = 0; b < l; b++) sW += cosBlk[bBase[b] + fr];
                    if (sW < minNeedCos) { failed = true; break; }
                }
                if (failed) continue;

                int minCosW = int.MaxValue;
                for (int idx = 0; idx < Nrep; idx++)
                {
                    int sW = 0;
                    for (int b = 0; b < l; b++) sW += cosBlk[bBase[b] + idx];
                    if (sW < minNeedCos)
                    {
                        failRing[ringPtr & 15] = idx;
                        ringPtr++;
                        failed = true;
                        break;
                    }
                    if (sW < minCosW) minCosW = sW;
                }
                if (failed) continue;

                for (int s = 1; s <= 4; s++)
                {
                    BoundInfo bi;
                    if (!extraBounds.TryGetValue(n0 + s, out bi) || minSub <= bi.LB || minCosW + s <= bi.LB) continue;

                    int nFull = n0 + s;
                    byte[] Gfull = new byte[k * nFull];
                    int kSub = k - 1;
                    for (int r = 0; r < kSub; r++)
                        for (int c = 0; c < n0; c++) Gfull[r * nFull + c] = G0[r * n0 + c];
                    for (int b = 0; b < l; b++)
                    {
                        byte cb = cVec[b];
                        int off = b * m;
                        if (cb != 0)
                            for (int j = 0; j < m; j++) Gfull[kSub * nFull + off + j] = f.Mul[cb * q + eb[j]];
                    }
                    for (int c = n0; c < nFull; c++) Gfull[kSub * nFull + c] = 1;

                    if (f.Rank(Gfull, k, nFull) == k)
                    {
                        int dExact = evalFull.MinWeightFast(Gfull, nFull, 1);
                        if (dExact > bi.LB && dExact <= bi.UB)
                        {
                            Array.Clear(Hist, 0, nFull + 1);
                            Hist[dExact] = 1;
                            RecordCandidateHit(f, nFull, k, dExact, Gfull, Hist, "EigenConstX", extraBounds, ref hitsCount, bestLock);
                            lock (bestLock)
                            {
                                if (dExact > globalBestMinW) { globalBestMinW = dExact; globalBestPenalty = 0; globalBestG = (byte[])Gfull.Clone(); }
                            }
                            return true;
                        }
                        else if (dExact == bi.LB && fullMLong <= 3000000L)
                        {
                            TryBitsetKohnert(f, evalFull, Gfull, nFull, k, dExact, fullMLong, extraBounds, threads, ref hitsCount, bestLock, sw, stageEndMs);
                            if (hitsCount > 0) return true;
                        }
                    }
                }
            }
            return false;
        }

        private static byte[] AppendRawCols(byte[] G, int n0, int k, List<byte[]> cols)
        {
            int nNew = n0 + cols.Count;
            byte[] Gnew = new byte[k * nNew];
            for (int r = 0; r < k; r++)
            {
                for (int c = 0; c < n0; c++) Gnew[r * nNew + c] = G[r * n0 + c];
                for (int j = 0; j < cols.Count; j++) Gnew[r * nNew + n0 + j] = cols[j][r];
            }
            return Gnew;
        }

        private static byte[] IndexToProjectiveCol(int q, int k, long idx, long[] leadOffsets, long[] powQ)
        {
            int lead = k - 1;
            for (int l = 0; l < k; l++)
            {
                if (idx >= leadOffsets[l] && (l == k - 1 || idx < leadOffsets[l + 1]))
                {
                    lead = l;
                    break;
                }
            }
            byte[] v = new byte[k];
            v[lead] = 1;
            long rem = idx - leadOffsets[lead];
            for (int r = k - 1; r > lead; r--)
            {
                v[r] = (byte)(rem % q);
                rem /= q;
            }
            return v;
        }

        private static byte DotRaw(GFField f, byte[] u, byte[] v, int k)
        {
            int q = f.Q;
            byte s = 0;
            for (int r = 0; r < k; r++)
            {
                byte ur = u[r];
                byte vr = v[r];
                if (ur != 0 && vr != 0) s = f.Add[s * q + f.Mul[ur * q + vr]];
            }
            return s;
        }

        private static void TryBitsetKohnert(
            GFField f, Evaluator evalFull, byte[] Gbase, int n0, int k, int d0, long fullMLong,
            Dictionary<int, BoundInfo> extraBounds, int threads, ref int hitsCount, object bestLock,
            Stopwatch sw, long deadlineMs)
        {
            BoundInfo bi1, bi2, bi3;
            bool want11 = extraBounds.TryGetValue(n0 + 1, out bi1) && (d0 + 1 > bi1.LB) && (d0 + 1 <= bi1.UB);
            bool want21 = extraBounds.TryGetValue(n0 + 2, out bi2) && (d0 + 1 > bi2.LB) && (d0 + 1 <= bi2.UB);
            bool want22 = extraBounds.TryGetValue(n0 + 2, out bi2) && (d0 + 2 > bi2.LB) && (d0 + 2 <= bi2.UB);
            bool want33 = extraBounds.TryGetValue(n0 + 3, out bi3) && (d0 + 3 > bi3.LB) && (d0 + 3 <= bi3.UB);
            if (!want11 && !want21 && !want22 && !want33) return;

            List<byte[]> bad0, bad1, bad2;
            int minFound = evalFull.CollectLowWeightProjective(
                Gbase, n0, d0, (want22 || want33), want33,
                3001, 16385, 32769, out bad0, out bad1, out bad2);
            if (minFound < d0 || bad0.Count == 0 || bad0.Count > 3000) return;

            int q = f.Q;
            long[] powQ = new long[k + 1];
            powQ[0] = 1;
            for (int i = 1; i <= k; i++) powQ[i] = powQ[i - 1] * q;
            long[] leadOffsets = new long[k];
            long acc = 0;
            for (int l = 0; l < k; l++)
            {
                leadOffsets[l] = acc;
                acc += powQ[k - 1 - l];
            }

            int maxCols = (int)Math.Min(fullMLong, 650000L);
            long stride = (fullMLong <= maxCols) ? 1L : Math.Max(1L, fullMLong / maxCols);
            List<byte[]> admCols = new List<byte[]>();
            object admLock = new object();
            int found11 = 0;
            int localHits = hitsCount;

            Parallel.For(0, maxCols, new ParallelOptions { MaxDegreeOfParallelism = threads }, (ci, st) =>
            {
                if (sw.ElapsedMilliseconds >= deadlineMs || Volatile.Read(ref found11) != 0) { st.Stop(); return; }
                long idx = (stride == 1L) ? (long)ci : ((long)ci * 1000003L % fullMLong);
                byte[] v = IndexToProjectiveCol(q, k, idx, leadOffsets, powQ);
                for (int i = 0; i < bad0.Count; i++)
                    if (DotRaw(f, bad0[i], v, k) == 0) return;

                if (want11)
                {
                    if (Interlocked.Exchange(ref found11, 1) == 0)
                    {
                        byte[] G1 = AppendRawCols(Gbase, n0, k, new List<byte[]> { v });
                        if (evalFull.MinWeightFast(G1, n0 + 1, 1) >= d0 + 1)
                        {
                            int[] h1 = new int[n0 + 2]; h1[d0 + 1] = 1;
                            RecordCandidateHit(f, n0 + 1, k, d0 + 1, G1, h1, "BitsetKohnert11", extraBounds, ref localHits, bestLock);
                        }
                    }
                    st.Stop();
                    return;
                }

                if (want22 || want33)
                {
                    lock (admLock)
                    {
                        if (admCols.Count < 4000) admCols.Add(v);
                    }
                }
            });
            hitsCount = localHits;
            if (Volatile.Read(ref found11) != 0) return;

            if ((want22 || want33) && admCols.Count >= 2 && bad1.Count <= 16384)
            {
                int candN = Math.Min(admCols.Count, 1500);
                int[] z1Cnt = new int[candN];
                int[] ord = new int[candN];
                Parallel.For(0, candN, new ParallelOptions { MaxDegreeOfParallelism = threads }, ci =>
                {
                    byte[] v = admCols[ci];
                    int cnt = 0;
                    for (int i = 0; i < bad1.Count; i++)
                        if (DotRaw(f, bad1[i], v, k) == 0) cnt++;
                    z1Cnt[ci] = cnt;
                    ord[ci] = ci;
                });
                Array.Sort(z1Cnt, ord);

                int L = Math.Min(320, candN);
                int w1 = Math.Max(1, (bad1.Count + 63) / 64);
                ulong[][] z1Bits = new ulong[L][];
                for (int i = 0; i < L; i++) z1Bits[i] = new ulong[w1];
                Parallel.For(0, L, new ParallelOptions { MaxDegreeOfParallelism = threads }, i =>
                {
                    byte[] v = admCols[ord[i]];
                    ulong[] bits = z1Bits[i];
                    for (int j = 0; j < bad1.Count; j++)
                        if (DotRaw(f, bad1[j], v, k) == 0) bits[j >> 6] |= (1UL << (j & 63));
                });

                if (want22)
                {
                    for (int a = 0; a < L && sw.ElapsedMilliseconds < deadlineMs; a++)
                    {
                        ulong[] ba = z1Bits[a];
                        for (int b = a + 1; b < L; b++)
                        {
                            ulong[] bb = z1Bits[b];
                            bool disj = true;
                            for (int w = 0; w < w1; w++) if ((ba[w] & bb[w]) != 0UL) { disj = false; break; }
                            if (disj)
                            {
                                byte[] G2 = AppendRawCols(Gbase, n0, k, new List<byte[]> { admCols[ord[a]], admCols[ord[b]] });
                                int dEx = evalFull.MinWeightFast(G2, n0 + 2, 1);
                                if (dEx >= d0 + 2 && dEx <= bi2.UB)
                                {
                                    int[] h2 = new int[n0 + 3]; h2[dEx] = 1;
                                    RecordCandidateHit(f, n0 + 2, k, dEx, G2, h2, "BitsetKohnert22", extraBounds, ref hitsCount, bestLock);
                                    return;
                                }
                            }
                        }
                    }
                }

                if (want33 && L >= 3 && bad2.Count <= 32768)
                {
                    int L3 = Math.Min(180, L);
                    int w2 = Math.Max(1, (bad2.Count + 63) / 64);
                    ulong[][] z2Bits = new ulong[L3][];
                    for (int i = 0; i < L3; i++) z2Bits[i] = new ulong[w2];
                    Parallel.For(0, L3, new ParallelOptions { MaxDegreeOfParallelism = threads }, i =>
                    {
                        byte[] v = admCols[ord[i]];
                        ulong[] bits = z2Bits[i];
                        for (int j = 0; j < bad2.Count; j++)
                            if (DotRaw(f, bad2[j], v, k) == 0) bits[j >> 6] |= (1UL << (j & 63));
                    });

                    ulong[] orZ1 = new ulong[w1];
                    ulong[] andZ2 = new ulong[w2];
                    for (int a = 0; a < L3 && sw.ElapsedMilliseconds < deadlineMs; a++)
                    {
                        ulong[] b1a = z1Bits[a];
                        ulong[] b2a = z2Bits[a];
                        for (int b = a + 1; b < L3 && sw.ElapsedMilliseconds < deadlineMs; b++)
                        {
                            ulong[] b1b = z1Bits[b];
                            bool disj1 = true;
                            for (int w = 0; w < w1; w++) if ((b1a[w] & b1b[w]) != 0UL) { disj1 = false; break; }
                            if (!disj1) continue;

                            for (int w = 0; w < w1; w++) orZ1[w] = b1a[w] | b1b[w];
                            ulong[] b2b = z2Bits[b];
                            for (int w = 0; w < w2; w++) andZ2[w] = b2a[w] & b2b[w];

                            for (int c = b + 1; c < L3; c++)
                            {
                                ulong[] b1c = z1Bits[c];
                                bool ok1 = true;
                                for (int w = 0; w < w1; w++) if ((orZ1[w] & b1c[w]) != 0UL) { ok1 = false; break; }
                                if (!ok1) continue;
                                ulong[] b2c = z2Bits[c];
                                bool ok2 = true;
                                for (int w = 0; w < w2; w++) if ((andZ2[w] & b2c[w]) != 0UL) { ok2 = false; break; }
                                if (ok2)
                                {
                                    byte[] G3 = AppendRawCols(Gbase, n0, k, new List<byte[]> { admCols[ord[a]], admCols[ord[b]], admCols[ord[c]] });
                                    int dEx = evalFull.MinWeightFast(G3, n0 + 3, 1);
                                    if (dEx >= d0 + 3 && dEx <= bi3.UB)
                                    {
                                        int[] h3 = new int[n0 + 4]; h3[dEx] = 1;
                                        RecordCandidateHit(f, n0 + 3, k, dEx, G3, h3, "BitsetKohnert33", extraBounds, ref hitsCount, bestLock);
                                        return;
                                    }
                                }
                            }
                        }
                    }
                }
            }

            if (want21 && admCols.Count == 0 && bad0.Count <= 3000)
            {
                int sampleN = (int)Math.Min(fullMLong, 3000L);
                List<byte[]> candCols = new List<byte[]>(sampleN);
                int[] remCnt = new int[sampleN];
                int[] ord = new int[sampleN];
                for (int ci = 0; ci < sampleN; ci++)
                {
                    long idx = (fullMLong <= sampleN) ? (long)ci : ((long)ci * 100003L % fullMLong);
                    byte[] v = IndexToProjectiveCol(q, k, idx, leadOffsets, powQ);
                    candCols.Add(v);
                    int cnt = 0;
                    for (int i = 0; i < bad0.Count; i++) if (DotRaw(f, bad0[i], v, k) == 0) cnt++;
                    remCnt[ci] = cnt;
                    ord[ci] = ci;
                }
                Array.Sort(remCnt, ord);
                int L0 = Math.Min(240, sampleN);
                int w0 = Math.Max(1, (bad0.Count + 63) / 64);
                ulong[][] z0Bits = new ulong[L0][];
                for (int i = 0; i < L0; i++)
                {
                    z0Bits[i] = new ulong[w0];
                    byte[] v = candCols[ord[i]];
                    for (int j = 0; j < bad0.Count; j++)
                        if (DotRaw(f, bad0[j], v, k) == 0) z0Bits[i][j >> 6] |= (1UL << (j & 63));
                }
                for (int a = 0; a < L0 && sw.ElapsedMilliseconds < deadlineMs; a++)
                {
                    for (int b = a + 1; b < L0; b++)
                    {
                        bool disj = true;
                        for (int w = 0; w < w0; w++) if ((z0Bits[a][w] & z0Bits[b][w]) != 0UL) { disj = false; break; }
                        if (disj)
                        {
                            byte[] G21 = AppendRawCols(Gbase, n0, k, new List<byte[]> { candCols[ord[a]], candCols[ord[b]] });
                            int dEx = evalFull.MinWeightFast(G21, n0 + 2, 1);
                            if (dEx >= d0 + 1 && dEx <= bi2.UB)
                            {
                                int[] h21 = new int[n0 + 3]; h21[dEx] = 1;
                                RecordCandidateHit(f, n0 + 2, k, dEx, G21, h21, "BitsetKohnert21", extraBounds, ref hitsCount, bestLock);
                                return;
                            }
                        }
                    }
                }
            }
        }

        private static void TryKohnertExtension(
            GFField f, ProjectiveSpace pg, Evaluator evalFull, byte[] Gbase, int n0, int k, int dExact0,
            int[] W, Dictionary<int, BoundInfo> extraBounds, ref int hitsCount, object bestLock,
            Stopwatch sw, long stageEndMs)
        {
            List<int> badU = new List<int>();
            for (int u = 0; u < pg.M; u++) if (W[u] == dExact0) badU.Add(u);
            if (badU.Count == 0) return;

            BoundInfo bi1;
            if (extraBounds.TryGetValue(n0 + 1, out bi1) && dExact0 + 1 > bi1.LB && dExact0 + 1 <= bi1.UB)
            {
                for (int p = 0; p < pg.M; p++)
                {
                    bool ok = true;
                    for (int i = 0; i < badU.Count; i++)
                        if (pg.DotProj(badU[i], p) == 0) { ok = false; break; }
                    if (ok)
                    {
                        byte[] G1 = AppendCols(pg, Gbase, n0, k, new int[] { p });
                        int[] h1 = new int[n0 + 2]; h1[dExact0 + 1] = 1;
                        RecordCandidateHit(f, n0 + 1, k, dExact0 + 1, G1, h1, "OrbitKohnert1", extraBounds, ref hitsCount, bestLock);
                        return;
                    }
                }
            }

            BoundInfo bi2;
            if (extraBounds.TryGetValue(n0 + 2, out bi2) && dExact0 + 1 > bi2.LB && dExact0 + 1 <= bi2.UB && badU.Count <= 2500)
            {
                int sampleP1 = Math.Min(pg.M, 1500);
                int[] candP1 = new int[sampleP1];
                int[] remCnt = new int[sampleP1];
                for (int idx = 0; idx < sampleP1; idx++)
                {
                    int p = (sampleP1 == pg.M) ? idx : ((idx * 100003) % pg.M);
                    int rem = 0;
                    for (int i = 0; i < badU.Count; i++) if (pg.DotProj(badU[i], p) == 0) rem++;
                    candP1[idx] = p;
                    remCnt[idx] = rem;
                }
                Array.Sort(remCnt, candP1);
                int topN = Math.Min(60, sampleP1);
                for (int ti = 0; ti < topN && sw.ElapsedMilliseconds < stageEndMs; ti++)
                {
                    int p1 = candP1[ti];
                    List<int> remU = new List<int>();
                    for (int i = 0; i < badU.Count; i++) if (pg.DotProj(badU[i], p1) == 0) remU.Add(badU[i]);
                    if (remU.Count == 0)
                    {
                        byte[] G2ext = AppendCols(pg, Gbase, n0, k, new int[] { p1, 0 });
                        int[] h2 = new int[n0 + 3]; h2[dExact0 + 1] = 1;
                        RecordCandidateHit(f, n0 + 2, k, dExact0 + 1, G2ext, h2, "OrbitKohnert2", extraBounds, ref hitsCount, bestLock);
                        return;
                    }
                    for (int p2 = 0; p2 < pg.M; p2++)
                    {
                        bool ok = true;
                        for (int i = 0; i < remU.Count; i++) if (pg.DotProj(remU[i], p2) == 0) { ok = false; break; }
                        if (ok)
                        {
                            byte[] G2ext = AppendCols(pg, Gbase, n0, k, new int[] { p1, p2 });
                            int[] h2 = new int[n0 + 3]; h2[dExact0 + 1] = 1;
                            RecordCandidateHit(f, n0 + 2, k, dExact0 + 1, G2ext, h2, "OrbitKohnert2", extraBounds, ref hitsCount, bestLock);
                            return;
                        }
                    }
                }
            }
        }

        private static void RunSeedMode(
            GFField f, string seedFile, string seedMode, string seedBlocks, int expectedDBase,
            int nArg, int kArg, int dTargetArg, int seconds, int threads, Dictionary<int, BoundInfo> extraBounds)
        {
            string[] lines = File.ReadAllLines(seedFile);
            string[] hdr = lines[0].Trim().Split(new char[] { ' ', '\t' }, StringSplitOptions.RemoveEmptyEntries);
            int q = int.Parse(hdr[0]);
            int n0 = int.Parse(hdr[1]);
            int kBase = int.Parse(hdr[2]);
            if (q != f.Q) f = new GFField(q);

            byte[] Gbase = new byte[kBase * n0];
            for (int r = 0; r < kBase; r++)
            {
                string[] rowToks = lines[r + 1].Trim().Split(new char[] { ' ', '\t' }, StringSplitOptions.RemoveEmptyEntries);
                for (int c = 0; c < n0; c++) Gbase[r * n0 + c] = (byte)int.Parse(rowToks[c]);
            }
            if (f.Rank(Gbase, kBase, n0) != kBase)
            {
                Console.WriteLine("[SeedMode] ERROR: Seed matrix rank < kBase");
                return;
            }

            Evaluator evalBase = new Evaluator(f, kBase);
            int dBase = evalBase.MinWeightFast(Gbase, n0, 1);
            Console.WriteLine(string.Format("[SeedMode:{0}] Loaded [{1}, {2}, {3}]_{4}", seedMode, n0, kBase, dBase, q));
            if (expectedDBase > 0 && dBase < expectedDBase)
            {
                Console.WriteLine(string.Format("[SeedMode] ABORT: dBase={0} < expected={1} (DAG parse mismatch)", dBase, expectedDBase));
                return;
            }

            object bestLock = new object();
            int hitsCount = 0;
            Stopwatch sw = Stopwatch.StartNew();
            long deadlineMs = (long)seconds * 1000L;

            if (seedMode == "eigen_scan" || seedMode == "coset_sa")
            {
                int kFull = kBase + 1;
                Evaluator evalFull = new Evaluator(f, kFull);
                int[] Hist = new int[n0 + 16];
                int dummyW = 0;
                long dummyP = long.MaxValue;
                byte[] dummyG = null;

                // Collect candidate block decompositions (blockLens) for n0
                List<int[]> blockConfigs = new List<int[]>();
                if (!string.IsNullOrEmpty(seedBlocks))
                {
                    string[] bTok = seedBlocks.Split(',');
                    int[] arr = new int[bTok.Length];
                    int sum = 0;
                    for (int i = 0; i < bTok.Length; i++) { arr[i] = int.Parse(bTok[i]); sum += arr[i]; }
                    if (sum == n0) blockConfigs.Add(arr);
                }
                for (int l = 2; l <= 12; l++)
                {
                    if (n0 % l == 0)
                    {
                        int m = n0 / l;
                        if (m >= 2)
                        {
                            int[] arr = new int[l];
                            for (int i = 0; i < l; i++) arr[i] = m;
                            blockConfigs.Add(arr);
                        }
                    }
                }

                // Scan each target s in 1..4
                for (int s = 1; s <= 4; s++)
                {
                    int nFull = n0 + s;
                    BoundInfo bi;
                    if (!extraBounds.TryGetValue(nFull, out bi)) continue;
                    int dNeed = bi.LB + 1;
                    if (dBase < dNeed) continue;

                    Console.WriteLine(string.Format("  Scanning EigenConstX s={0} -> [{1}, {2}] target>={3} (LB={4})",
                        s, nFull, kFull, dNeed, bi.LB));

                    foreach (int[] bLens in blockConfigs)
                    {
                        int numB = bLens.Length;
                        int[] bOffs = new int[numB];
                        int acc = 0;
                        for (int b = 0; b < numB; b++) { bOffs[b] = acc; acc += bLens[b]; }

                        long totalProj = 0;
                        long pPow = 1;
                        for (int b = 0; b < numB; b++) { totalProj += pPow; if (totalProj > 20000) break; pPow *= q; }

                        int scanLimit = (totalProj <= 16000) ? (int)totalProj : 8000;
                        for (byte zeta = 1; zeta < q; zeta++)
                        {
                            if (sw.ElapsedMilliseconds >= deadlineMs) break;
                            byte[][] eigenBlocks = new byte[numB][];
                            for (int b = 0; b < numB; b++)
                            {
                                int m = bLens[b];
                                eigenBlocks[b] = new byte[m];
                                byte cur = 1;
                                for (int col = m - 1; col >= 0; col--)
                                {
                                    eigenBlocks[b][col] = cur;
                                    cur = f.Mul[cur * q + zeta];
                                }
                            }

                            bool foundHit = false;
                            Parallel.For(0, scanLimit, new ParallelOptions { MaxDegreeOfParallelism = threads }, (trial, loopState) =>
                            {
                                if (sw.ElapsedMilliseconds >= deadlineMs || foundHit) { loopState.Stop(); return; }
                                byte[] cVec = new byte[numB];
                                if (totalProj <= 16000)
                                {
                                    int rem = trial;
                                    int lead = 0;
                                    long blkCnt = 1;
                                    for (int r = 1; r < numB; r++) blkCnt *= q;
                                    while (lead < numB - 1 && rem >= blkCnt) { rem -= (int)blkCnt; lead++; blkCnt /= q; }
                                    cVec[lead] = 1;
                                    int tmp = rem;
                                    for (int r = numB - 1; r > lead; r--) { cVec[r] = (byte)(tmp % q); tmp /= q; }
                                }
                                else
                                {
                                    Random trng = new Random(trial * 2654435761u.GetHashCode() ^ zeta);
                                    bool allZ = true;
                                    for (int b = 0; b < numB; b++) { cVec[b] = (byte)trng.Next(q); if (cVec[b] != 0) allZ = false; }
                                    if (allZ) cVec[0] = 1;
                                }

                                byte[] vZeta = new byte[n0];
                                for (int b = 0; b < numB; b++)
                                {
                                    byte cb = cVec[b];
                                    int m = bLens[b];
                                    int off = bOffs[b];
                                    if (cb != 0)
                                    {
                                        byte[] eb = eigenBlocks[b];
                                        for (int j = 0; j < m; j++) vZeta[off + j] = f.Mul[cb * q + eb[j]];
                                    }
                                }

                                if (evalBase.CheckCosetDistance(Gbase, vZeta, n0, dNeed - s))
                                {
                                    byte[] Gfull = new byte[kFull * nFull];
                                    for (int r = 0; r < kBase; r++)
                                        for (int c = 0; c < n0; c++) Gfull[r * nFull + c] = Gbase[r * n0 + c];
                                    for (int c = 0; c < n0; c++) Gfull[kBase * nFull + c] = vZeta[c];
                                    for (int c = n0; c < nFull; c++) Gfull[kBase * nFull + c] = 1;

                                    if (f.Rank(Gfull, kFull, nFull) == kFull)
                                    {
                                        int dExact = evalFull.MinWeightFast(Gfull, nFull, 1);
                                        if (dExact >= dNeed && dExact <= bi.UB)
                                        {
                                            int[] hLoc = new int[nFull + 1];
                                            hLoc[dExact] = 1;
                                            RecordCandidateHit(f, nFull, kFull, dExact, Gfull, hLoc, "SeedEigenX", extraBounds, ref hitsCount, bestLock);
                                            foundHit = true;
                                            loopState.Stop();
                                        }
                                    }
                                }
                            });
                            if (foundHit) break;
                        }
                    }
                }

                    if (seedMode == "coset_sa" && hitsCount == 0 && sw.ElapsedMilliseconds < deadlineMs)
                {
                    long qkBase = 1;
                    for (int r = 0; r < kBase; r++) { qkBase *= q; if (qkBase > 270000) break; }
                    if (qkBase <= 270000)
                    {
                        RunDeepHoleCosetSA(f, evalFull, Gbase, n0, kBase, dBase, (int)qkBase, extraBounds,
                            ref hitsCount, bestLock, threads, sw, deadlineMs);
                    }
                }
            }
            else if (seedMode == "kohnert")
            {
                long mLong = 0; long pPow = 1;
                for (int r = 0; r < kBase; r++) { mLong += pPow; pPow *= q; }
                if (mLong > 5500000) { Console.WriteLine("[Kohnert] M too large: " + mLong); return; }

                Console.WriteLine(string.Format("  [Kohnert] Running BitsetKohnert on [{0},{1},{2}] (M={3})", n0, kBase, dBase, mLong));
                TryBitsetKohnert(f, evalBase, Gbase, n0, kBase, dBase, mLong, extraBounds, threads, ref hitsCount, bestLock, sw, deadlineMs);
            }
            Console.WriteLine(string.Format("[SeedMode Done @ {0:F2}s] Hits={1}", sw.Elapsed.TotalSeconds, hitsCount));
        }

        private static unsafe void RunDeepHoleCosetSA(
            GFField f, Evaluator evalFull, byte[] Gbase, int n0, int kBase, int dBase, int n0Codewords,
            Dictionary<int, BoundInfo> extraBounds, ref int hitsCount, object bestLock,
            int threads, Stopwatch sw, long deadlineMs)
        {
            int q = f.Q;
            int kFull = kBase + 1;

            // Enumerate all N0 = q^kBase codewords of C0 into a flat byte buffer
            byte[] codewords = new byte[n0Codewords * n0];
            // Gray-free base-q build via DP on digits
            for (int u = 1; u < n0Codewords; u++)
            {
                int p = u;
                int pos = 0;
                while (p % q == 0) { p /= q; pos++; }
                int d = p % q;
                int baseU = u - d * IntPow(q, pos);
                int dst = u * n0;
                int src = baseU * n0;
                int rOff = pos * n0;
                for (int j = 0; j < n0; j++)
                    codewords[dst + j] = f.Add[codewords[src + j] * q + f.Mul[d * q + Gbase[rOff + j]]];
            }

            for (int s = 1; s <= 4 && sw.ElapsedMilliseconds < deadlineMs; s++)
            {
                int nFull = n0 + s;
                BoundInfo bi;
                if (!extraBounds.TryGetValue(nFull, out bi)) continue;
                int dNeed = bi.LB + 1;
                if (dBase < dNeed) continue;
                int eTarget = dNeed - s;
                if (eTarget < 1) eTarget = 1;

                int foundForS = 0;
                int hitsShared = hitsCount;
                Parallel.For(0, threads, new ParallelOptions { MaxDegreeOfParallelism = threads }, tid =>
                {
                    Random rng = new Random(unchecked(Environment.TickCount * 911 ^ (tid * 27449 + n0 * 13 + s * 97)));
                    byte[] v = new byte[n0];
                    int[] wCoset = new int[n0Codewords];
                    int[] tabuUntil = new int[n0];
                    List<int> watch = new List<int>(512);
                    int restart = 0;

                    while (sw.ElapsedMilliseconds < deadlineMs && Volatile.Read(ref foundForS) == 0)
                    {
                        restart++;
                        for (int j = 0; j < n0; j++) v[j] = (byte)rng.Next(q);

                        // Vectorized initial coset weights (excluding u=0? no, check all u: v + c_u)
                        int curMin = n0 + 1;
                        long curPen = 0;
                        watch.Clear();
                        fixed (byte* pCW = codewords)
                        fixed (byte* pAdd = f.Add)
                        {
                            for (int u = 0; u < n0Codewords; u++)
                            {
                                byte* cu = pCW + u * n0;
                                int w = 0;
                                for (int j = 0; j < n0; j++)
                                    if (pAdd[v[j] * q + cu[j]] != 0) w++;
                                wCoset[u] = w;
                                if (w < curMin) curMin = w;
                                if (w < eTarget)
                                {
                                    long g = eTarget - w;
                                    curPen += g * g * 1000L;
                                }
                                else if (w == eTarget) curPen += 1;
                            }
                        }

                        if (curMin >= eTarget)
                        {
                            if (EmitDeepHoleHit(f, evalFull, Gbase, v, n0, nFull, kBase, kFull, s, dNeed, bi.UB, extraBounds, ref hitsShared, bestLock))
                            {
                                Interlocked.Exchange(ref foundForS, 1);
                                return;
                            }
                        }

                        for (int u = 0; u < n0Codewords; u++)
                            if (wCoset[u] <= curMin + 1 && watch.Count < 384) watch.Add(u);

                        Array.Clear(tabuUntil, 0, n0);
                        int noImp = 0;
                        long bestPen = curPen;
                        int bestMin = curMin;
                        int maxIters = 1200;

                        for (int iter = 1; iter <= maxIters && sw.ElapsedMilliseconds < deadlineMs && Volatile.Read(ref foundForS) == 0; iter++)
                        {
                            // Find a min-weight uBad
                            int uBad = -1;
                            int lw = n0 + 1;
                            for (int wi = 0; wi < watch.Count; wi++)
                            {
                                int u = watch[wi];
                                if (wCoset[u] < lw) { lw = wCoset[u]; uBad = u; if (lw <= curMin) break; }
                            }
                            if (uBad < 0) break;

                            // Columns j where v[j] + cw[uBad, j] == 0
                            List<int> candJ = new List<int>(n0 - lw + 4);
                            int uOff = uBad * n0;
                            for (int j = 0; j < n0; j++)
                                if (f.Add[v[j] * q + codewords[uOff + j]] == 0) candJ.Add(j);
                            if (candJ.Count == 0) break;

                            int bestJ = -1;
                            byte bestVal = 0;
                            long bestMovePen = long.MaxValue;
                            int colTry = Math.Min(candJ.Count, 14);
                            int wCnt = watch.Count;

                            for (int ci = 0; ci < colTry; ci++)
                            {
                                int j = (candJ.Count <= 14) ? candJ[ci] : candJ[rng.Next(candJ.Count)];
                                byte oldV = v[j];
                                bool isTabu = (tabuUntil[j] > iter);
                                for (byte nv = 0; nv < q; nv++)
                                {
                                    if (nv == oldV) continue;
                                    long mPen = curPen;
                                    for (int wi = 0; wi < wCnt; wi++)
                                    {
                                        int u = watch[wi];
                                        byte cwuj = codewords[u * n0 + j];
                                        bool wasZ = (f.Add[oldV * q + cwuj] == 0);
                                        bool nowZ = (f.Add[nv * q + cwuj] == 0);
                                        if (wasZ == nowZ) continue;
                                        int wOld = wCoset[u];
                                        int wNew = wasZ ? (wOld + 1) : (wOld - 1);
                                        if (wOld < eTarget) { long g = eTarget - wOld; mPen -= g * g * 1000L; }
                                        else if (wOld == eTarget) mPen -= 1;
                                        if (wNew < eTarget) { long g = eTarget - wNew; mPen += g * g * 1000L; }
                                        else if (wNew == eTarget) mPen += 1;
                                    }
                                    if (isTabu && mPen >= bestPen) continue;
                                    if (mPen < bestMovePen) { bestMovePen = mPen; bestJ = j; bestVal = nv; }
                                }
                            }
                            if (bestJ < 0)
                            {
                                bestJ = candJ[rng.Next(candJ.Count)];
                                bestVal = (byte)((v[bestJ] + 1 + rng.Next(q - 1)) % q);
                            }

                            byte prevV = v[bestJ];
                            v[bestJ] = bestVal;
                            tabuUntil[bestJ] = iter + rng.Next(6, 16);

                            int newMin = n0 + 1;
                            long newPen = 0;
                            watch.Clear();
                            fixed (byte* pCW = codewords)
                            fixed (byte* pAdd = f.Add)
                            {
                                for (int u = 0; u < n0Codewords; u++)
                                {
                                    byte cwj = pCW[u * n0 + bestJ];
                                    bool wasZ = (pAdd[prevV * q + cwj] == 0);
                                    bool nowZ = (pAdd[bestVal * q + cwj] == 0);
                                    int wu = wCoset[u];
                                    if (wasZ != nowZ)
                                    {
                                        wu = wasZ ? (wu + 1) : (wu - 1);
                                        wCoset[u] = wu;
                                    }
                                    if (wu < newMin) newMin = wu;
                                    if (wu < eTarget) { long g = eTarget - wu; newPen += g * g * 1000L; }
                                    else if (wu == eTarget) newPen += 1;
                                }
                            }
                            curMin = newMin;
                            curPen = newPen;
                            for (int u = 0; u < n0Codewords; u++)
                                if (wCoset[u] <= curMin + 1 && watch.Count < 384) watch.Add(u);

                            if (curMin >= eTarget)
                            {
                                if (EmitDeepHoleHit(f, evalFull, Gbase, v, n0, nFull, kBase, kFull, s, dNeed, bi.UB, extraBounds, ref hitsShared, bestLock))
                                {
                                    Interlocked.Exchange(ref foundForS, 1);
                                    return;
                                }
                            }

                            if (curPen < bestPen || curMin > bestMin)
                            {
                                if (curPen < bestPen) bestPen = curPen;
                                if (curMin > bestMin) bestMin = curMin;
                                noImp = 0;
                            }
                            else
                            {
                                noImp++;
                                if (noImp > 140) break;
                            }
                        }
                    }
                });
                hitsCount = hitsShared;
                if (foundForS != 0) break;
            }
        }

        private static bool EmitDeepHoleHit(
            GFField f, Evaluator evalFull, byte[] Gbase, byte[] v, int n0, int nFull, int kBase, int kFull,
            int s, int dNeed, int ub, Dictionary<int, BoundInfo> extraBounds, ref int hitsCount, object bestLock)
        {
            byte[] Gfull = new byte[kFull * nFull];
            for (int r = 0; r < kBase; r++)
                for (int c = 0; c < n0; c++) Gfull[r * nFull + c] = Gbase[r * n0 + c];
            for (int c = 0; c < n0; c++) Gfull[kBase * nFull + c] = v[c];
            for (int c = n0; c < nFull; c++) Gfull[kBase * nFull + c] = 1;
            if (f.Rank(Gfull, kFull, nFull) != kFull) return false;
            int dExact = evalFull.MinWeightFast(Gfull, nFull, 1);
            if (dExact >= dNeed && dExact <= ub)
            {
                int[] hLoc = new int[nFull + 1];
                hLoc[dExact] = 1;
                RecordCandidateHit(f, nFull, kFull, dExact, Gfull, hLoc, "DeepHoleCosetX", extraBounds, ref hitsCount, bestLock);
                return true;
            }
            return false;
        }

        private static byte[] AppendCols(ProjectiveSpace pg, byte[] G, int n0, int k, int[] pts)
        {
            int nNew = n0 + pts.Length;
            byte[] Gnew = new byte[k * nNew];
            for (int r = 0; r < k; r++)
            {
                for (int c = 0; c < n0; c++) Gnew[r * nNew + c] = G[r * n0 + c];
                for (int j = 0; j < pts.Length; j++) Gnew[r * nNew + n0 + j] = pg.Vecs[pts[j] * k + r];
            }
            return Gnew;
        }

        private static void RunTrueQuasiTwistedOnce(
            GFField f, PolyGF polyGF, ProjectiveSpace pg, Evaluator eval,
            List<FactorCacheEntry> factorEntries, Dictionary<int, List<FactorCacheEntry>> entriesByM,
            int n, int k, int dTarget, Dictionary<int, BoundInfo> extraBounds, Random rng, int[] W, int[] Hist,
            List<SeedItem> topSeeds, ref int hitsCount, object bestLock,
            ref int globalBestMinW, ref long globalBestPenalty, ref byte[] globalBestG,
            Stopwatch sw, long stageEndMs)
        {
            int q = f.Q;
            // Prioritize exact target n (45%), n-1..n-3 for Construction X (40%), and n+1..n+10 for light puncturing (15%)
            int roll = rng.Next(100);
            int targetLen;
            if (roll < 45) targetLen = n;
            else if (roll < 85) targetLen = Math.Max(k, n - 1 - rng.Next(3));
            else targetLen = n + 1 + rng.Next(10);

            // Pick a valid (m, l) with l * m == targetLen and m >= k (preferring m >= 4)
            List<int> validMs = new List<int>();
            foreach (KeyValuePair<int, List<FactorCacheEntry>> kv in entriesByM)
            {
                int mm = kv.Key;
                if (mm >= k && targetLen % mm == 0)
                {
                    // Check if at least one lambda can realize deg k
                    List<FactorCacheEntry> lst = kv.Value;
                    for (int i = 0; i < lst.Count; i++)
                    {
                        if (lst[i].CanMakeDeg.Length > k && lst[i].CanMakeDeg[k]) { validMs.Add(mm); break; }
                    }
                }
            }
            if (validMs.Count == 0) return;
            int mPicked = validMs[rng.Next(validMs.Count)];
            if (mPicked < 4 && validMs.Count > 1 && rng.Next(4) != 0)
                mPicked = validMs[rng.Next(validMs.Count)];

            List<FactorCacheEntry> mEntries = entriesByM[mPicked];
            List<FactorCacheEntry> capEntries = new List<FactorCacheEntry>();
            for (int i = 0; i < mEntries.Count; i++)
                if (mEntries[i].CanMakeDeg.Length > k && mEntries[i].CanMakeDeg[k]) capEntries.Add(mEntries[i]);
            if (capEntries.Count == 0) return;

            FactorCacheEntry fe = capEntries[rng.Next(capEntries.Count)];
            ConstaDivisor cd = polyGF.SampleDivisorOfDeg(fe, k, rng);
            if (cd == null) return;
            int l = targetLen / mPicked;

            int m = cd.M;
            int n0 = l * m;
            byte[] xm = BuildXmMinusLam(f, m, cd.Lam);

            byte[][] mults = new byte[l][];
            mults[0] = new byte[] { 1 };
            for (int b = 1; b < l; b++)
            {
                mults[b] = new byte[k];
                for (int i = 0; i < k; i++) mults[b][i] = (byte)rng.Next(q);
            }

            byte[] G = new byte[k * n0];
            FillConstacyclicBlock(f, polyGF, k, m, cd.Lam, cd.G, G, n0, 0);
            for (int b = 1; b < l; b++)
            {
                byte[] ab = polyGF.MulMod(cd.G, PolyGF.Trim(mults[b]), xm);
                FillConstacyclicBlock(f, polyGF, k, m, cd.Lam, ab, G, n0, b * m);
            }

            if (l == 1)
            {
                int minFast = eval.MinWeightFast(G, n0, Math.Max(2, dTarget + (n0 > n ? (n0 - n) - 4 : -4)));
                if (minFast >= dTarget - 4)
                {
                    int d0 = eval.EvaluateFull(G, n0, W, Hist);
                    HandleLengthAndPuncture(f, pg, eval, G, n0, n, k, dTarget, d0, W, Hist, extraBounds, rng,
                        topSeeds, ref hitsCount, bestLock, ref globalBestMinW, ref globalBestPenalty, ref globalBestG, sw, stageEndMs, "QT1");
                }
                return;
            }

            int targetN0 = dTarget + (n0 - n);
            if (targetN0 < 2) targetN0 = 2;
            int curD = eval.EvaluateFull(G, n0, W, Hist);
            long curPen = ComputePenalty(Hist, n0, targetN0);
            HandleLengthAndPuncture(f, pg, eval, G, n0, n, k, dTarget, curD, W, Hist, extraBounds, rng,
                topSeeds, ref hitsCount, bestLock, ref globalBestMinW, ref globalBestPenalty, ref globalBestG, sw, stageEndMs, "QT");

            int steps = (pg.M <= 120000) ? 360 : 180;
            for (int st = 0; st < steps && sw.ElapsedMilliseconds < stageEndMs; st++)
            {
                int bIdx = rng.Next(1, l);
                int cIdx = rng.Next(k);
                byte oldVal = mults[bIdx][cIdx];
                byte newVal = (byte)((oldVal + 1 + rng.Next(q - 1)) % q);
                mults[bIdx][cIdx] = newVal;

                byte[] ab = polyGF.MulMod(cd.G, PolyGF.Trim(mults[bIdx]), xm);
                byte[] backupBlock = new byte[k * m];
                for (int r = 0; r < k; r++)
                    for (int j = 0; j < m; j++) backupBlock[r * m + j] = G[r * n0 + bIdx * m + j];
                FillConstacyclicBlock(f, polyGF, k, m, cd.Lam, ab, G, n0, bIdx * m);

                int minFast = eval.MinWeightFast(G, n0, curD - 1);
                if (minFast < curD - 1 && rng.Next(10) != 0)
                {
                    mults[bIdx][cIdx] = oldVal;
                    for (int r = 0; r < k; r++)
                        for (int j = 0; j < m; j++) G[r * n0 + bIdx * m + j] = backupBlock[r * m + j];
                    continue;
                }

                int newD = eval.EvaluateFull(G, n0, W, Hist);
                long newPen = ComputePenalty(Hist, n0, targetN0);

                bool accept = (newD > curD) || (newD == curD && newPen <= curPen);
                if (!accept && newD >= curD - 1 && st < steps / 2 && rng.Next(20) == 0) accept = true;

                if (accept)
                {
                    curD = newD;
                    curPen = newPen;
                    if (newD >= targetN0 - 4)
                    {
                        HandleLengthAndPuncture(f, pg, eval, G, n0, n, k, dTarget, newD, W, Hist, extraBounds, rng,
                            topSeeds, ref hitsCount, bestLock, ref globalBestMinW, ref globalBestPenalty, ref globalBestG, sw, stageEndMs, "QT");
                    }
                }
                else
                {
                    mults[bIdx][cIdx] = oldVal;
                    for (int r = 0; r < k; r++)
                        for (int j = 0; j < m; j++) G[r * n0 + bIdx * m + j] = backupBlock[r * m + j];
                }
            }
        }

        private static void RunTrueMultiTwistedOnce(
            GFField f, PolyGF polyGF, ProjectiveSpace pg, Evaluator eval,
            List<FactorCacheEntry> factorEntries,
            int n, int k, int dTarget, Dictionary<int, BoundInfo> extraBounds, Random rng, int[] W, int[] Hist,
            List<SeedItem> topSeeds, ref int hitsCount, object bestLock,
            ref int globalBestMinW, ref long globalBestPenalty, ref byte[] globalBestG,
            Stopwatch sw, long stageEndMs)
        {
            int q = f.Q;
            int k1 = rng.Next(1, k);
            int k2 = k - k1;
            if (factorEntries.Count < 2) return;

            ConstaDivisor d1 = null, d2 = null;
            int c1 = 1, c2 = 1, n0 = 0;
            for (int tries = 0; tries < 50; tries++)
            {
                FactorCacheEntry fe1 = factorEntries[rng.Next(factorEntries.Count)];
                if (fe1.M < k1 || fe1.CanMakeDeg.Length <= k1 || !fe1.CanMakeDeg[k1]) continue;
                FactorCacheEntry fe2 = factorEntries[rng.Next(factorEntries.Count)];
                if (fe2.M < k2 || fe2.CanMakeDeg.Length <= k2 || !fe2.CanMakeDeg[k2]) continue;

                int maxC1 = (n + 4 - fe2.M) / fe1.M;
                if (maxC1 < 1) continue;
                int tc1 = rng.Next(1, maxC1 + 1);
                int targetN0 = -1;
                int tc2 = 1;
                for (int off = 0; off <= 4; off++)
                {
                    int delta = (off == 0) ? 0 : ((off % 2 == 1) ? -((off + 1) / 2) : (off / 2));
                    int candN0 = n + delta;
                    int r2 = candN0 - tc1 * fe1.M;
                    if (r2 >= fe2.M && r2 % fe2.M == 0)
                    {
                        tc2 = r2 / fe2.M;
                        targetN0 = candN0;
                        break;
                    }
                }
                if (targetN0 <= 0 || tc2 < 1) continue;

                ConstaDivisor a = polyGF.SampleDivisorOfDeg(fe1, k1, rng);
                ConstaDivisor b = polyGF.SampleDivisorOfDeg(fe2, k2, rng);
                if (a == null || b == null) continue;
                byte[] g = polyGF.Gcd(a.H, b.H);
                if (PolyGF.Deg(g) != 0) continue;

                d1 = a; d2 = b; c1 = tc1; c2 = tc2; n0 = targetN0; break;
            }
            if (d1 == null) return;

            byte[] xm1 = BuildXmMinusLam(f, d1.M, d1.Lam);
            byte[] xm2 = BuildXmMinusLam(f, d2.M, d2.Lam);
            byte[][] mult1 = new byte[c1][];
            byte[][] mult2 = new byte[c2][];
            mult1[0] = new byte[] { 1 };
            mult2[0] = new byte[] { 1 };
            for (int i = 1; i < c1; i++)
            {
                mult1[i] = new byte[k1];
                for (int j = 0; j < k1; j++) mult1[i][j] = (byte)rng.Next(q);
            }
            for (int i = 1; i < c2; i++)
            {
                mult2[i] = new byte[k2];
                for (int j = 0; j < k2; j++) mult2[i][j] = (byte)rng.Next(q);
            }

            byte[] G = new byte[k * n0];
            int offCol = 0;
            for (int i = 0; i < c1; i++)
            {
                byte[] ab = (i == 0) ? d1.G : polyGF.MulMod(d1.G, PolyGF.Trim(mult1[i]), xm1);
                FillConstacyclicBlock(f, polyGF, k, d1.M, d1.Lam, ab, G, n0, offCol);
                offCol += d1.M;
            }
            for (int i = 0; i < c2; i++)
            {
                byte[] ab = (i == 0) ? d2.G : polyGF.MulMod(d2.G, PolyGF.Trim(mult2[i]), xm2);
                FillConstacyclicBlock(f, polyGF, k, d2.M, d2.Lam, ab, G, n0, offCol);
                offCol += d2.M;
            }
            if (f.Rank(G, k, n0) != k) return;

            int targetN0D = Math.Max(2, dTarget + (n0 - n));
            int curD = eval.EvaluateFull(G, n0, W, Hist);
            long curPen = ComputePenalty(Hist, n0, targetN0D);
            HandleLengthAndPuncture(f, pg, eval, G, n0, n, k, dTarget, curD, W, Hist, extraBounds, rng,
                topSeeds, ref hitsCount, bestLock, ref globalBestMinW, ref globalBestPenalty, ref globalBestG, sw, stageEndMs, "MT");

            if (c1 + c2 <= 2) return;
            int steps = (pg.M <= 120000) ? 300 : 140;
            for (int st = 0; st < steps && sw.ElapsedMilliseconds < stageEndMs; st++)
            {
                bool pickGrp1 = (c1 > 1) && (c2 == 1 || rng.Next(2) == 0);
                int bIdx = pickGrp1 ? rng.Next(1, c1) : rng.Next(1, c2);
                byte[] mArr = pickGrp1 ? mult1[bIdx] : mult2[bIdx];
                int cIdx = rng.Next(mArr.Length);
                byte oldVal = mArr[cIdx];
                mArr[cIdx] = (byte)((oldVal + 1 + rng.Next(q - 1)) % q);

                int blkOff = pickGrp1 ? (bIdx * d1.M) : (c1 * d1.M + bIdx * d2.M);
                int blkM = pickGrp1 ? d1.M : d2.M;
                byte blkLam = pickGrp1 ? d1.Lam : d2.Lam;
                byte[] blkG = pickGrp1 ? d1.G : d2.G;
                byte[] blkXm = pickGrp1 ? xm1 : xm2;

                byte[] backup = new byte[k * blkM];
                for (int r = 0; r < k; r++)
                    for (int j = 0; j < blkM; j++) backup[r * blkM + j] = G[r * n0 + blkOff + j];

                byte[] ab = polyGF.MulMod(blkG, PolyGF.Trim(mArr), blkXm);
                FillConstacyclicBlock(f, polyGF, k, blkM, blkLam, ab, G, n0, blkOff);

                int minFast = eval.MinWeightFast(G, n0, curD - 1);
                if (minFast < curD - 1 && rng.Next(10) != 0)
                {
                    mArr[cIdx] = oldVal;
                    for (int r = 0; r < k; r++)
                        for (int j = 0; j < blkM; j++) G[r * n0 + blkOff + j] = backup[r * blkM + j];
                    continue;
                }

                int newD = eval.EvaluateFull(G, n0, W, Hist);
                long newPen = ComputePenalty(Hist, n0, targetN0D);
                if (newD > curD || (newD == curD && newPen <= curPen))
                {
                    curD = newD;
                    curPen = newPen;
                    if (newD >= targetN0D - 4)
                    {
                        HandleLengthAndPuncture(f, pg, eval, G, n0, n, k, dTarget, newD, W, Hist, extraBounds, rng,
                            topSeeds, ref hitsCount, bestLock, ref globalBestMinW, ref globalBestPenalty, ref globalBestG, sw, stageEndMs, "MT");
                    }
                }
                else
                {
                    mArr[cIdx] = oldVal;
                    for (int r = 0; r < k; r++)
                        for (int j = 0; j < blkM; j++) G[r * n0 + blkOff + j] = backup[r * blkM + j];
                }
            }
        }

        private static void HandleLengthAndPuncture(
            GFField f, ProjectiveSpace pg, Evaluator eval, byte[] G, int n0, int nTarget, int k,
            int dTarget, int d0, int[] W, int[] Hist, Dictionary<int, BoundInfo> extraBounds, Random rng,
            List<SeedItem> topSeeds, ref int hitsCount, object bestLock,
            ref int globalBestMinW, ref long globalBestPenalty, ref byte[] globalBestG,
            Stopwatch sw, long stageEndMs, string tag)
        {
            if (n0 <= nTarget)
            {
                if (n0 == nTarget)
                {
                    long pen = ComputePenalty(Hist, n0, dTarget);
                    OfferSeed(G, d0, pen, dTarget, topSeeds, bestLock, ref globalBestMinW, ref globalBestPenalty, ref globalBestG);
                }
                CheckAndScanConstructionX(f, pg, eval, G, n0, k, d0, W, Hist, extraBounds, ref hitsCount, bestLock);
                return;
            }

            int[] Wwork = (int[])W.Clone();
            List<int> activeCols = new List<int>(n0);
            for (int c = 0; c < n0; c++) activeCols.Add(c);
            int[] colProj = new int[n0];
            byte[] tmp = new byte[k];
            for (int c = 0; c < n0; c++)
            {
                for (int r = 0; r < k; r++) tmp[r] = G[r * n0 + c];
                colProj[c] = pg.NormalizePoint(tmp);
                if (colProj[c] < 0) colProj[c] = 0;
            }

            while (activeCols.Count > nTarget && sw.ElapsedMilliseconds < stageEndMs)
            {
                int curMin = activeCols.Count + 1;
                for (int u = 0; u < pg.M; u++) if (Wwork[u] < curMin) curMin = Wwork[u];
                if (curMin < dTarget - 3) return;

                List<int> lowU = new List<int>();
                for (int u = 0; u < pg.M; u++)
                {
                    if (Wwork[u] <= curMin + 1)
                    {
                        lowU.Add(u);
                        if (lowU.Count >= 512) break;
                    }
                }

                int bestPos = -1;
                int bestCost = int.MaxValue;
                int sampleCols = Math.Min(activeCols.Count, 32);
                for (int s = 0; s < sampleCols; s++)
                {
                    int pos = (activeCols.Count <= 32) ? s : rng.Next(activeCols.Count);
                    int pIdx = colProj[activeCols[pos]];
                    int cost = 0;
                    for (int i = 0; i < lowU.Count; i++)
                    {
                        int u = lowU[i];
                        if (pg.DotProj(u, pIdx) != 0)
                            cost += (Wwork[u] == curMin) ? 100 : 1;
                    }
                    if (cost < bestCost) { bestCost = cost; bestPos = pos; }
                }
                int remProj = colProj[activeCols[bestPos]];
                activeCols.RemoveAt(bestPos);
                for (int u = 0; u < pg.M; u++)
                    if (pg.DotProj(u, remProj) != 0) Wwork[u]--;
            }

            if (activeCols.Count != nTarget) return;
            byte[] Gp = new byte[k * nTarget];
            for (int j = 0; j < nTarget; j++)
            {
                int oc = activeCols[j];
                for (int r = 0; r < k; r++) Gp[r * nTarget + j] = G[r * n0 + oc];
            }
            if (f.Rank(Gp, k, nTarget) != k) return;
            int dPunc = eval.EvaluateFull(Gp, nTarget, W, Hist);
            long penP = ComputePenalty(Hist, nTarget, dTarget);
            OfferSeed(Gp, dPunc, penP, dTarget, topSeeds, bestLock, ref globalBestMinW, ref globalBestPenalty, ref globalBestG);
            if (dPunc >= dTarget - 1)
                CheckAndScanConstructionX(f, pg, eval, Gp, nTarget, k, dPunc, W, Hist, extraBounds, ref hitsCount, bestLock);
        }

        private static byte[] BuildGreedyFullRankMatrix(GFField f, ProjectiveSpace pg, int k, int n, int dTarget, Random rng, int[] W)
        {
            byte[] G = new byte[k * n];
            for (int r = 0; r < k; r++) G[r * n + r] = 1;
            Array.Clear(W, 0, pg.M);
            for (int r = 0; r < k; r++)
            {
                int pIdx = pg.Offsets[r];
                for (int u = 0; u < pg.M; u++)
                    if (pg.DotProj(u, pIdx) != 0) W[u]++;
            }

            int[] lowSet = new int[2048];
            for (int c = k; c < n; c++)
            {
                int curMin = c + 1;
                for (int u = 0; u < pg.M; u++)
                    if (W[u] < curMin) curMin = W[u];

                int lowCnt = 0;
                for (int u = 0; u < pg.M; u++)
                {
                    if (W[u] <= curMin + 1)
                    {
                        lowSet[lowCnt++] = u;
                        if (lowCnt >= 2048) break;
                    }
                }

                int bestP = rng.Next(pg.M);
                int bestHits = -1;
                int bestMinHits = -1;
                for (int trial = 0; trial < 32; trial++)
                {
                    int candP = rng.Next(pg.M);
                    int minHits = 0;
                    int totHits = 0;
                    for (int i = 0; i < lowCnt; i++)
                    {
                        int u = lowSet[i];
                        if (pg.DotProj(u, candP) != 0)
                        {
                            totHits++;
                            if (W[u] == curMin) minHits++;
                        }
                    }
                    if (minHits > bestMinHits || (minHits == bestMinHits && totHits > bestHits))
                    {
                        bestMinHits = minHits;
                        bestHits = totHits;
                        bestP = candP;
                    }
                }

                int pOff = bestP * k;
                for (int r = 0; r < k; r++) G[r * n + c] = pg.Vecs[pOff + r];
                for (int u = 0; u < pg.M; u++)
                    if (pg.DotProj(u, bestP) != 0) W[u]++;
            }
            return G;
        }

        private static byte[] BuildRandomFullRankMatrix(GFField f, ProjectiveSpace pg, int k, int n, Random rng)
        {
            byte[] G = new byte[k * n];
            for (int r = 0; r < k; r++) G[r * n + r] = 1;
            for (int c = k; c < n; c++)
            {
                int pIdx = rng.Next(pg.M);
                for (int r = 0; r < k; r++) G[r * n + c] = pg.Vecs[pIdx * k + r];
            }
            return G;
        }

        private static void RecordCandidateHit(
            GFField f, int n, int k, int dExact, byte[] G, int[] Hist, string method,
            Dictionary<int, BoundInfo> extraBounds, ref int hitsCount, object bestLock)
        {
            if (NoDirectAtN && n == PrimaryTargetN) return;
            BoundInfo bi;
            if (!extraBounds.TryGetValue(n, out bi)) return;
            int lb = bi.LB;
            if (dExact <= lb || dExact > bi.UB) return;

            int ad = Hist[dExact];
            string fname = string.Format("hit_q{0}_n{1}_k{2}_d{3}_{4}_{5}.json",
                f.Q, n, k, dExact, method, Guid.NewGuid().ToString("N").Substring(0, 6));
            string fpath = Path.Combine(OutputDir, fname);

            StringBuilder sb = new StringBuilder();
            sb.Append("{\n");
            sb.Append(string.Format("  \"q\": {0},\n", f.Q));
            sb.Append(string.Format("  \"n\": {0},\n", n));
            sb.Append(string.Format("  \"k\": {0},\n", k));
            sb.Append(string.Format("  \"d\": {0},\n", dExact));
            sb.Append(string.Format("  \"codetables_lb_cached\": {0},\n", lb));
            sb.Append(string.Format("  \"A_d_proj\": {0},\n", ad));
            sb.Append(string.Format("  \"A_d\": {0},\n", ad * (f.Q - 1)));
            sb.Append(string.Format("  \"method\": \"{0}\",\n", method));
            sb.Append("  \"G\": [\n");
            for (int r = 0; r < k; r++)
            {
                sb.Append("    [");
                for (int c = 0; c < n; c++)
                {
                    if (c > 0) sb.Append(",");
                    sb.Append(G[r * n + c]);
                }
                sb.Append(r + 1 < k ? "],\n" : "]\n");
            }
            sb.Append("  ]\n");
            sb.Append("}\n");

            lock (FileLock)
            {
                File.WriteAllText(fpath, sb.ToString(), new UTF8Encoding(false));
                Interlocked.Increment(ref hitsCount);
                Console.WriteLine(string.Format(
                    "  [*** HIT ***] GF({0}) [{1}, {2}, {3}] (LB={4}, A_d={5}) via {6} -> {7}",
                    f.Q, n, k, dExact, lb, ad * (f.Q - 1), method, fname));
            }
        }

        private static long ComputePenalty(int[] Hist, int n, int dTarget)
        {
            long pen = 0;
            for (int w = 0; w < dTarget; w++)
            {
                int cnt = Hist[w];
                if (cnt > 0)
                {
                    long gap = dTarget - w;
                    pen += cnt * gap * gap * 10000L;
                }
            }
            pen += Hist[dTarget];
            return pen;
        }

        private static void CheckAndScanConstructionX(
            GFField f, ProjectiveSpace pg, Evaluator eval, byte[] G, int n0, int k,
            int d0, int[] W, int[] Hist, Dictionary<int, BoundInfo> extraBounds,
            ref int hitsCount, object bestLock)
        {
            RecordCandidateHit(f, n0, k, d0, G, Hist, "direct", extraBounds, ref hitsCount, bestLock);

            bool anyExtUseful = false;
            for (int delta = 1; delta <= 5; delta++)
            {
                BoundInfo bi;
                if (extraBounds.TryGetValue(n0 + delta, out bi) && d0 + delta > bi.LB)
                {
                    anyExtUseful = true;
                    break;
                }
            }
            if (!anyExtUseful || pg.M > 400000) return;

            List<int> lowU = new List<int>();
            List<int> lowW = new List<int>();
            for (int u = 0; u < pg.M; u++)
            {
                if (W[u] < d0 + 4)
                {
                    lowU.Add(u);
                    lowW.Add(W[u]);
                    if (lowU.Count > 4000) return;
                }
            }

            int bestV = -1;
            int bestNewMin = d0;
            List<int> topV = new List<int>();
            for (int v = 0; v < pg.M; v++)
            {
                int minZero = d0 + 4;
                for (int idx = 0; idx < lowU.Count; idx++)
                {
                    if (lowW[idx] >= minZero) continue;
                    if (pg.DotProj(lowU[idx], v) == 0)
                        minZero = lowW[idx];
                }
                if (minZero > bestNewMin)
                {
                    bestNewMin = minZero;
                    bestV = v;
                }
                if (minZero >= d0 + 1 && topV.Count < 80) topV.Add(v);
            }

            if (bestV >= 0 && bestNewMin > d0)
            {
                int delta = Math.Min(4, bestNewMin - d0);
                for (int dl = 1; dl <= delta; dl++)
                {
                    int nExt = n0 + dl;
                    BoundInfo bi;
                    int lbExt = extraBounds.TryGetValue(nExt, out bi) ? bi.LB : (d0 + dl);
                    if (d0 + dl > lbExt)
                    {
                        byte[] Gext = BuildCodim1Extension(f, pg, G, n0, k, bestV, dl);
                        if (Gext != null && f.Rank(Gext, k, nExt) == k)
                        {
                            int[] Wext = new int[pg.M];
                            int[] Hext = new int[nExt + 1];
                            int dExt = eval.EvaluateFull(Gext, nExt, Wext, Hext);
                            if (dExt > lbExt)
                                RecordCandidateHit(f, nExt, k, dExt, Gext, Hext, "ConstX1", extraBounds, ref hitsCount, bestLock);
                        }
                    }
                }
            }

            if (f.Q >= 3 && k >= 3 && lowU.Count <= 200 && topV.Count >= 2)
            {
                int maxDelta2 = Math.Min(f.Q, 5);
                for (int i = 0; i < Math.Min(topV.Count, 30); i++)
                {
                    for (int j = i + 1; j < Math.Min(topV.Count, 30); j++)
                    {
                        int v1 = topV[i], v2 = topV[j];
                        int minBoth = d0 + maxDelta2;
                        for (int idx = 0; idx < lowU.Count; idx++)
                        {
                            if (lowW[idx] >= minBoth) continue;
                            if (pg.DotProj(lowU[idx], v1) == 0 && pg.DotProj(lowU[idx], v2) == 0)
                                minBoth = lowW[idx];
                        }
                        int delta = minBoth - d0;
                        if (delta < 2) continue;
                        if (delta > maxDelta2) delta = maxDelta2;

                        int nExt = n0 + delta + 1;
                        BoundInfo bi;
                        int lbExt = extraBounds.TryGetValue(nExt, out bi) ? bi.LB : (d0 + delta);
                        if (d0 + delta > lbExt)
                        {
                            byte[] Gext = BuildCodim2Extension(f, pg, G, n0, k, v1, v2, delta);
                            if (Gext != null && f.Rank(Gext, k, nExt) == k)
                            {
                                int[] Wext = new int[pg.M];
                                int[] Hext = new int[nExt + 1];
                                int dExt = eval.EvaluateFull(Gext, nExt, Wext, Hext);
                                if (dExt > lbExt)
                                    RecordCandidateHit(f, nExt, k, dExt, Gext, Hext, "ConstX2", extraBounds, ref hitsCount, bestLock);
                            }
                        }
                    }
                }
            }
        }

        private static byte[] BuildCodim1Extension(GFField f, ProjectiveSpace pg, byte[] G, int n0, int k, int vIdx, int delta)
        {
            int q = f.Q;
            byte[] v = new byte[k];
            for (int r = 0; r < k; r++) v[r] = pg.Vecs[vIdx * k + r];
            int piv = -1;
            for (int r = 0; r < k; r++) if (v[r] != 0) { piv = r; break; }
            if (piv < 0) return null;

            byte invPiv = f.Inv[v[piv]];
            List<byte[]> basis = new List<byte[]>();
            for (int r = 0; r < k; r++)
            {
                if (r == piv) continue;
                byte[] b = new byte[k];
                b[r] = 1;
                b[piv] = f.Mul[f.Neg[v[r]] * q + invPiv];
                basis.Add(b);
            }
            byte[] bk = new byte[k];
            bk[piv] = invPiv;
            basis.Add(bk);

            int nExt = n0 + delta;
            byte[] Gext = new byte[k * nExt];
            for (int row = 0; row < k; row++)
            {
                byte[] b = basis[row];
                for (int c = 0; c < n0; c++)
                {
                    byte s = 0;
                    for (int r = 0; r < k; r++)
                        if (b[r] != 0 && G[r * n0 + c] != 0)
                            s = f.Add[s * q + f.Mul[b[r] * q + G[r * n0 + c]]];
                    Gext[row * nExt + c] = s;
                }
                if (row == k - 1)
                    for (int c = n0; c < nExt; c++) Gext[row * nExt + c] = 1;
            }
            return Gext;
        }

        private static byte[] BuildCodim2Extension(GFField f, ProjectiveSpace pg, byte[] G, int n0, int k, int v1Idx, int v2Idx, int delta)
        {
            int q = f.Q;
            if (delta + 1 > q + 1) return null;
            byte[,] H = new byte[2, k];
            for (int c = 0; c < k; c++)
            {
                H[0, c] = pg.Vecs[v1Idx * k + c];
                H[1, c] = pg.Vecs[v2Idx * k + c];
            }
            int[] pivs = new int[2] { -1, -1 };
            int r = 0;
            for (int c = 0; c < k && r < 2; c++)
            {
                int piv = -1;
                for (int i = r; i < 2; i++) if (H[i, c] != 0) { piv = i; break; }
                if (piv < 0) continue;
                if (piv != r)
                {
                    for (int j = 0; j < k; j++) { byte t = H[r, j]; H[r, j] = H[piv, j]; H[piv, j] = t; }
                }
                byte inv = f.Inv[H[r, c]];
                for (int j = 0; j < k; j++) H[r, j] = f.Mul[H[r, j] * q + inv];
                for (int i = 0; i < 2; i++)
                {
                    if (i != r && H[i, c] != 0)
                    {
                        byte fac = H[i, c];
                        for (int j = 0; j < k; j++)
                            H[i, j] = f.Sub[H[i, j] * q + f.Mul[fac * q + H[r, j]]];
                    }
                }
                pivs[r++] = c;
            }
            if (r < 2) return null;

            List<byte[]> basis = new List<byte[]>();
            for (int fc = 0; fc < k; fc++)
            {
                if (fc == pivs[0] || fc == pivs[1]) continue;
                byte[] b = new byte[k];
                b[fc] = 1;
                b[pivs[0]] = f.Neg[H[0, fc]];
                b[pivs[1]] = f.Neg[H[1, fc]];
                basis.Add(b);
            }
            byte[] c0 = new byte[k]; c0[pivs[0]] = 1;
            byte[] c1 = new byte[k]; c1[pivs[1]] = 1;
            basis.Add(c0);
            basis.Add(c1);

            int mdsLen = delta + 1;
            int nExt = n0 + mdsLen;
            byte[] Gext = new byte[k * nExt];
            for (int row = 0; row < k; row++)
            {
                byte[] b = basis[row];
                for (int col = 0; col < n0; col++)
                {
                    byte s = 0;
                    for (int rr = 0; rr < k; rr++)
                        if (b[rr] != 0 && G[rr * n0 + col] != 0)
                            s = f.Add[s * q + f.Mul[b[rr] * q + G[rr * n0 + col]]];
                    Gext[row * nExt + col] = s;
                }
            }
            for (int j = 0; j < delta; j++)
            {
                Gext[(k - 2) * nExt + n0 + j] = 1;
                Gext[(k - 1) * nExt + n0 + j] = (byte)j;
            }
            Gext[(k - 2) * nExt + n0 + delta] = 0;
            Gext[(k - 1) * nExt + n0 + delta] = 1;
            return Gext;
        }

        private static void RunGuidedProjectiveTabu(
            GFField f, ProjectiveSpace pg, Evaluator eval, byte[] startG, int n, int k, int dTarget,
            Dictionary<int, BoundInfo> extraBounds, Random rng, int[] W, int[] Hist,
            ref int hitsCount, object bestLock, ref int globalBestMinW, ref long globalBestPenalty, ref byte[] globalBestG,
            Stopwatch sw, long deadlineMs)
        {
            byte[] G = (byte[])startG.Clone();
            if (f.Rank(G, k, n) != k)
                G = BuildRandomFullRankMatrix(f, pg, k, n, rng);

            int[] colProj = new int[n];
            byte[] tmpCol = new byte[k];
            for (int c = 0; c < n; c++)
            {
                for (int r = 0; r < k; r++) tmpCol[r] = G[r * n + c];
                colProj[c] = pg.NormalizePoint(tmpCol);
                if (colProj[c] < 0) colProj[c] = rng.Next(pg.M);
            }

            int minW = eval.EvaluateFull(G, n, W, Hist);
            long curPen = ComputePenalty(Hist, n, dTarget);
            long bestRunPen = curPen;
            int bestRunMinW = minW;
            byte[] bestRunG = (byte[])G.Clone();
            int[] bestRunColProj = (int[])colProj.Clone();

            if (minW >= dTarget)
            {
                CheckAndScanConstructionX(f, pg, eval, G, n, k, minW, W, Hist, extraBounds, ref hitsCount, bestLock);
            }

            List<int> watch = new List<int>(4096);
            for (int u = 0; u < pg.M; u++)
                if (W[u] <= dTarget + 1) watch.Add(u);

            int[] tabuUntil = new int[n];
            int maxIters = 3000;
            int noImprove = 0;
            int[] badCols = new int[n];
            int[] candPts = new int[192];

            for (int iter = 1; iter <= maxIters && sw.ElapsedMilliseconds < deadlineMs; iter++)
            {
                if (minW >= dTarget)
                {
                    CheckAndScanConstructionX(f, pg, eval, G, n, k, minW, W, Hist, extraBounds, ref hitsCount, bestLock);
                    dTarget = minW + 1;
                    watch.Clear();
                    for (int u = 0; u < pg.M; u++)
                        if (W[u] <= dTarget + 1) watch.Add(u);
                    curPen = ComputePenalty(Hist, n, dTarget);
                    bestRunPen = curPen;
                    bestRunG = (byte[])G.Clone();
                    bestRunColProj = (int[])colProj.Clone();
                }

                int uBad = -1;
                int lowestSeen = dTarget;
                for (int i = 0; i < watch.Count; i++)
                {
                    int u = watch[i];
                    int wu = W[u];
                    if (wu < lowestSeen)
                    {
                        lowestSeen = wu;
                        uBad = u;
                        if (wu <= minW) break;
                    }
                }
                if (uBad < 0) break;

                if (rng.Next(3) == 0)
                {
                    List<int> allBad = new List<int>();
                    for (int i = 0; i < watch.Count; i++)
                        if (W[watch[i]] < dTarget) allBad.Add(watch[i]);
                    if (allBad.Count > 0) uBad = allBad[rng.Next(allBad.Count)];
                }

                int badColCnt = 0;
                for (int j = 0; j < n; j++)
                    if (pg.DotProj(uBad, colProj[j]) == 0) badCols[badColCnt++] = j;
                if (badColCnt == 0) break;

                int candPtCnt = 0;
                int numSamplePts = (pg.M <= 150000 && watch.Count <= 2500) ? 160 : (watch.Count <= 3500 ? 96 : 48);
                for (int s = 0; s < numSamplePts * 3 && candPtCnt < numSamplePts; s++)
                {
                    int p = rng.Next(pg.M);
                    if (pg.DotProj(uBad, p) != 0) candPts[candPtCnt++] = p;
                }
                if (candPtCnt == 0) continue;

                int colStepLimit = Math.Min(badColCnt, 12);
                int bestMoveCol = -1;
                int bestMovePt = -1;
                long bestMovePen = long.MaxValue;

                int watchCnt = watch.Count;
                for (int ci = 0; ci < colStepLimit; ci++)
                {
                    int j = (badColCnt <= 12) ? badCols[ci] : badCols[rng.Next(badColCnt)];
                    int oldP = colProj[j];
                    bool isTabu = (tabuUntil[j] > iter);

                    byte[] oldDots = new byte[watchCnt];
                    for (int wi = 0; wi < watchCnt; wi++)
                        oldDots[wi] = pg.DotProj(watch[wi], oldP);

                    for (int pi = 0; pi < candPtCnt; pi++)
                    {
                        int newP = candPts[pi];
                        if (newP == oldP) continue;

                        long pen = curPen;
                        for (int wi = 0; wi < watchCnt; wi++)
                        {
                            int u = watch[wi];
                            int wu = W[u];
                            bool wasNz = (oldDots[wi] != 0);
                            bool nowNz = (pg.DotProj(u, newP) != 0);
                            if (wasNz == nowNz) continue;
                            int wNew = wasNz ? (wu - 1) : (wu + 1);

                            if (wu < dTarget)
                            {
                                long gOld = dTarget - wu;
                                pen -= gOld * gOld * 10000L;
                            }
                            else if (wu == dTarget) pen -= 1L;

                            if (wNew < dTarget)
                            {
                                long gNew = dTarget - wNew;
                                pen += gNew * gNew * 10000L;
                            }
                            else if (wNew == dTarget) pen += 1L;
                        }

                        if (isTabu && pen >= bestRunPen) continue;
                        if (pen < bestMovePen)
                        {
                            bestMovePen = pen;
                            bestMoveCol = j;
                            bestMovePt = newP;
                        }
                    }
                }

                if (bestMoveCol < 0)
                {
                    bestMoveCol = badCols[rng.Next(badColCnt)];
                    bestMovePt = candPts[rng.Next(candPtCnt)];
                }

                // SA threshold check if best move is a steep uphill jump
                if (bestMovePen > curPen)
                {
                    double deltaPen = (double)(bestMovePen - curPen);
                    double temp = Math.Max(4000.0, 40000.0 * Math.Exp(-3.0 * iter / maxIters));
                    if (deltaPen > 80000.0 && rng.NextDouble() >= Math.Exp(-deltaPen / temp))
                    {
                        noImprove++;
                        if (noImprove % 90 == 0)
                        {
                            // Reset to bestRunG + random 2-column kick
                            Buffer.BlockCopy(bestRunG, 0, G, 0, k * n);
                            Array.Copy(bestRunColProj, colProj, n);
                            for (int kick = 0; kick < 2; kick++)
                            {
                                int kc = rng.Next(n);
                                int kp = rng.Next(pg.M);
                                colProj[kc] = kp;
                                for (int r = 0; r < k; r++) G[r * n + kc] = pg.Vecs[kp * k + r];
                            }
                            if (f.Rank(G, k, n) != k)
                            {
                                Buffer.BlockCopy(bestRunG, 0, G, 0, k * n);
                                Array.Copy(bestRunColProj, colProj, n);
                            }
                            minW = eval.EvaluateFull(G, n, W, Hist);
                            curPen = ComputePenalty(Hist, n, dTarget);
                            watch.Clear();
                            for (int u = 0; u < pg.M; u++) if (W[u] <= dTarget + 1) watch.Add(u);
                        }
                        if (noImprove > 450) break;
                        continue;
                    }
                }

                int prevPt = colProj[bestMoveCol];
                colProj[bestMoveCol] = bestMovePt;
                for (int r = 0; r < k; r++)
                    G[r * n + bestMoveCol] = pg.Vecs[bestMovePt * k + r];

                if (f.Rank(G, k, n) != k)
                {
                    colProj[bestMoveCol] = prevPt;
                    for (int r = 0; r < k; r++)
                        G[r * n + bestMoveCol] = pg.Vecs[prevPt * k + r];
                    tabuUntil[bestMoveCol] = iter + 5;
                    continue;
                }

                tabuUntil[bestMoveCol] = iter + rng.Next(10, 28);

                Array.Clear(Hist, 0, n + 1);
                watch.Clear();
                int newMinW = n + 1;
                for (int u = 0; u < pg.M; u++)
                {
                    bool wasNz = (pg.DotProj(u, prevPt) != 0);
                    bool nowNz = (pg.DotProj(u, bestMovePt) != 0);
                    int wu = W[u];
                    if (wasNz != nowNz)
                    {
                        wu = wasNz ? (wu - 1) : (wu + 1);
                        W[u] = wu;
                    }
                    Hist[wu]++;
                    if (wu < newMinW) newMinW = wu;
                    if (wu <= dTarget + 1) watch.Add(u);
                }
                minW = newMinW;
                curPen = ComputePenalty(Hist, n, dTarget);

                if (curPen < bestRunPen || minW > bestRunMinW)
                {
                    bestRunPen = curPen;
                    if (minW > bestRunMinW) bestRunMinW = minW;
                    bestRunG = (byte[])G.Clone();
                    bestRunColProj = (int[])colProj.Clone();
                    noImprove = 0;
                    lock (bestLock)
                    {
                        if (minW > globalBestMinW || (minW == globalBestMinW && curPen < globalBestPenalty))
                        {
                            globalBestMinW = minW;
                            globalBestPenalty = curPen;
                            globalBestG = (byte[])G.Clone();
                        }
                    }
                }
                else
                {
                    noImprove++;
                    if (noImprove % 90 == 0)
                    {
                        Buffer.BlockCopy(bestRunG, 0, G, 0, k * n);
                        Array.Copy(bestRunColProj, colProj, n);
                        for (int kick = 0; kick < 2; kick++)
                        {
                            int kc = rng.Next(n);
                            int kp = rng.Next(pg.M);
                            colProj[kc] = kp;
                            for (int r = 0; r < k; r++) G[r * n + kc] = pg.Vecs[kp * k + r];
                        }
                        if (f.Rank(G, k, n) != k)
                        {
                            Buffer.BlockCopy(bestRunG, 0, G, 0, k * n);
                            Array.Copy(bestRunColProj, colProj, n);
                        }
                        minW = eval.EvaluateFull(G, n, W, Hist);
                        curPen = ComputePenalty(Hist, n, dTarget);
                        watch.Clear();
                        for (int u = 0; u < pg.M; u++) if (W[u] <= dTarget + 1) watch.Add(u);
                    }
                    if (noImprove > 450) break;
                }
            }
        }
    }
}
