using System;
using System.Collections.Generic;
using System.IO;
using System.Numerics;
using System.Text;

namespace AbelianGen
{
    public class ExtField
    {
        public int D;
        public long N;
        public byte[] P = new byte[33];
        public byte[] TR;
        public byte Zeta = 1;
        public long Clog = 0;
        public bool Ok = false;
    }

    public struct CosetInfo
    {
        public int D;
        public long T;
        public byte Alpha;
    }

    public struct CfgInfo
    {
        public int M;
        public byte Alpha;
        public int R;
        public int K;
        public int D0;
        public int D1;
        public long T0;
        public long T1;
    }

    class Program
    {
        private static int q, pchar;
        private static byte[,] ADD = new byte[16, 16];
        private static byte[,] MUL = new byte[16, 16];
        private static byte[] NEG = new byte[16];
        private static byte[] INV = new byte[16];
        private static byte OMEGA = 1;
        private static ExtField[] EXT = new ExtField[33];

        private static void InitField(int qq)
        {
            q = qq;
            if (q == 2 || q == 3 || q == 5 || q == 7)
            {
                pchar = q;
                for (int a = 0; a < q; a++)
                    for (int b = 0; b < q; b++)
                    {
                        ADD[a, b] = (byte)((a + b) % q);
                        MUL[a, b] = (byte)((a * b) % q);
                    }
            }
            else if (q == 4)
            {
                pchar = 2;
                for (int x = 0; x < 4; x++)
                    for (int y = 0; y < 4; y++)
                    {
                        int a = x & 1, b = x >> 1, c = y & 1, d = y >> 1;
                        ADD[x, y] = (byte)(x ^ y);
                        int r0 = (a * c + b * d) & 1;
                        int r1 = (a * d + b * c + b * d) & 1;
                        MUL[x, y] = (byte)(r0 | (r1 << 1));
                    }
            }
            else if (q == 8)
            {
                pchar = 2;
                for (int x = 0; x < 8; x++)
                    for (int y = 0; y < 8; y++)
                    {
                        ADD[x, y] = (byte)(x ^ y);
                        int r = 0;
                        for (int i = 0; i < 3; i++) if (((y >> i) & 1) != 0) r ^= (x << i);
                        for (int i = 4; i >= 3; i--) if (((r >> i) & 1) != 0) r ^= (0xB << (i - 3));
                        MUL[x, y] = (byte)r;
                    }
            }
            else if (q == 9)
            {
                pchar = 3;
                for (int x = 0; x < 9; x++)
                    for (int y = 0; y < 9; y++)
                    {
                        int a = x % 3, b = x / 3, c = y % 3, d = y / 3;
                        ADD[x, y] = (byte)(((a + c) % 3) + 3 * ((b + d) % 3));
                        int r0 = (a * c + b * d) % 3;
                        int r1 = (a * d + b * c + b * d) % 3;
                        MUL[x, y] = (byte)(r0 + 3 * r1);
                    }
            }
            else
            {
                throw new ArgumentException("Unsupported q=" + qq);
            }

            for (int a = 0; a < q; a++)
            {
                for (int b = 0; b < q; b++)
                {
                    if (ADD[a, b] == 0) NEG[a] = (byte)b;
                    if (a != 0 && MUL[a, b] == 1) INV[a] = (byte)b;
                }
            }

            OMEGA = 1;
            for (int g = 1; g < q; g++)
            {
                int x = 1, ord = 0;
                do
                {
                    x = MUL[x, g];
                    ord++;
                } while (x != 1);
                if (ord == q - 1)
                {
                    OMEGA = (byte)g;
                    break;
                }
            }
        }

        private static byte PowGF(byte a, int exp)
        {
            byte res = 1;
            for (int i = 0; i < exp; i++) res = MUL[res, a];
            return res;
        }

        private static long Gcd(long a, long b)
        {
            if (a < 0) a = -a;
            if (b < 0) b = -b;
            while (b != 0)
            {
                long t = a % b;
                a = b;
                b = t;
            }
            return a;
        }

        private static void MulZ(byte[] u, byte[] P, int d, byte[] r)
        {
            byte c = u[d - 1];
            byte nc = NEG[c];
            r[0] = MUL[nc, P[0]];
            for (int i = 1; i < d; i++) r[i] = ADD[u[i - 1], MUL[nc, P[i]]];
        }

        private static byte[] MulMod(byte[] a, byte[] b, byte[] P, int d)
        {
            byte[] r = new byte[d];
            byte[] tmp = new byte[d];
            for (int i = d - 1; i >= 0; i--)
            {
                MulZ(r, P, d, tmp);
                Array.Copy(tmp, r, d);
                byte bi = b[i];
                if (bi != 0)
                {
                    for (int j = 0; j < d; j++)
                        r[j] = ADD[r[j], MUL[a[j], bi]];
                }
            }
            return r;
        }

        private static byte[] PowMod(byte[] aBase, long exp, byte[] P, int d)
        {
            byte[] r = new byte[d];
            r[0] = 1;
            byte[] a = new byte[d];
            Array.Copy(aBase, a, d);
            while (exp > 0)
            {
                if ((exp & 1) != 0) r = MulMod(r, a, P, d);
                a = MulMod(a, a, P, d);
                exp >>= 1;
            }
            return r;
        }

        private static bool IsOne(byte[] a, int d)
        {
            if (a[0] != 1) return false;
            for (int i = 1; i < d; i++) if (a[i] != 0) return false;
            return true;
        }

        private static List<long> PrimeFactors(long n)
        {
            List<long> f = new List<long>();
            for (long p = 2; p * p <= n; p++)
            {
                if (n % p == 0)
                {
                    f.Add(p);
                    while (n % p == 0) n /= p;
                }
            }
            if (n > 1) f.Add(n);
            return f;
        }

        private static bool BuildExt(int d, long maxn)
        {
            ExtField X = new ExtField();
            EXT[d] = X;
            X.D = d;
            long qd = 1;
            for (int i = 0; i < d; i++)
            {
                if (qd > (maxn + 1) / q + 1) return false;
                qd *= q;
                if (qd - 1 > maxn) return false;
            }
            X.N = qd - 1;
            long n = X.N;
            List<long> pf = PrimeFactors(n);

            bool found = false;
            byte[] P = new byte[33];
            byte[] zz = new byte[d];
            for (long code = 1; code < qd && !found; code++)
            {
                long c = code;
                for (int i = 0; i < d; i++) { P[i] = (byte)(c % q); c /= q; }
                P[d] = 1;
                if (P[0] == 0) continue;

                Array.Clear(zz, 0, d);
                if (d == 1) zz[0] = NEG[P[0]];
                else zz[1] = 1;

                if (!IsOne(PowMod(zz, n, P, d), d)) continue;
                bool ok = true;
                for (int pi = 0; pi < pf.Count; pi++)
                {
                    if (IsOne(PowMod(zz, n / pf[pi], P, d), d)) { ok = false; break; }
                }
                if (ok)
                {
                    Array.Copy(P, X.P, 33);
                    found = true;
                }
            }
            if (!found) throw new InvalidOperationException("No primitive poly for d=" + d);

            X.TR = new byte[n];
            byte[] u = new byte[d];
            byte[] nxt = new byte[d];
            u[0] = 1;
            for (long e = 0; e < n; e++)
            {
                X.TR[e] = u[0];
                MulZ(u, X.P, d, nxt);
                Array.Copy(nxt, u, d);
            }
            if (!IsOne(u, d)) throw new InvalidOperationException("TR period error d=" + d);

            Array.Clear(zz, 0, d);
            if (d == 1) zz[0] = NEG[X.P[0]];
            else zz[1] = 1;
            byte[] ze = PowMod(zz, n / (q - 1), X.P, d);
            for (int i = 1; i < d; i++) if (ze[i] != 0) throw new InvalidOperationException("zeta not const");
            X.Zeta = ze[0];

            int kap = -1;
            if (q == 2) kap = 0;
            else
            {
                int x = 1;
                for (int kk = 0; kk < q - 1; kk++)
                {
                    if (x == OMEGA) { kap = kk; break; }
                    x = MUL[x, X.Zeta];
                }
            }
            if (kap < 0) throw new InvalidOperationException("kappa fail");
            X.Clog = (long)(((BigInteger)kap * (n / (q - 1))) % n);
            X.Ok = true;
            return true;
        }

        private static long CanonCoset(int d, long t)
        {
            long n = EXT[d].N;
            long best = t, x = t;
            for (int i = 0; i < d; i++)
            {
                x = (long)(((BigInteger)x * q) % n);
                if (x < best) best = x;
            }
            return best;
        }

        private static List<CosetInfo> CosetsFor(int m, int d)
        {
            ExtField X = EXT[d];
            long n = X.N;
            long baseVal = (q == 2) ? n : (n / (q - 1));
            long g = Gcd(m, baseVal);
            long step = baseVal / g;
            List<CosetInfo> res = new List<CosetInfo>();
            for (long t = 0; t < n; t += step)
            {
                long x = t;
                int sz = 0;
                bool canon = true;
                do
                {
                    x = (long)(((BigInteger)x * q) % n);
                    sz++;
                    if (x < t) canon = false;
                } while (x != t);
                if (sz != d || !canon) continue;
                int al = 1;
                if (q > 2)
                {
                    long A = (long)(((BigInteger)m * t / baseVal) % (q - 1));
                    for (long i = 0; i < A; i++) al = MUL[al, X.Zeta];
                }
                res.Add(new CosetInfo { D = d, T = t, Alpha = (byte)al });
            }
            return res;
        }

        private class Engine
        {
            public int M, R, K, D1, D2;
            public long N1Len, N2Len, T1, T2;
            public int N1, N2p, N2;
            public long Qsz, Delta1, GammaOrder;
            public byte[] Wtop, W1, W2;

            public bool Build(CfgInfo c, long Qmax)
            {
                M = c.M; R = c.R; K = c.K; D1 = c.D0; T1 = c.T0;
                N1Len = EXT[D1].N;
                long c1 = EXT[D1].Clog;
                long[] i1 = new long[M];
                long step1 = (N1Len - (T1 % N1Len)) % N1Len;
                for (int nu = 0; nu < M; nu++) i1[nu] = (long)(((BigInteger)step1 * nu) % N1Len);
                byte[] TR1 = EXT[D1].TR;

                if (R == 1)
                {
                    long g = Gcd(N1Len, Gcd(T1, c1));
                    if (g == 0) g = N1Len;
                    if (g > Qmax) return false;
                    N1 = (int)g; N2p = 1; N2 = 1; Qsz = N1; Delta1 = 0; D2 = 0; N2Len = 1; T2 = 0;
                    Wtop = new byte[N1];
                    for (int a = 0; a < N1; a++)
                    {
                        int w = 0;
                        for (int nu = 0; nu < M; nu++)
                        {
                            long idx = a + i1[nu];
                            if (idx >= N1Len) idx -= N1Len;
                            if (TR1[idx] != 0) w++;
                        }
                        Wtop[a] = (byte)w;
                    }
                    return true;
                }

                D2 = c.D1; T2 = c.T1;
                N2Len = EXT[D2].N;
                long c2 = EXT[D2].Clog;

                long o1 = N1Len / Gcd(N1Len, T1 == 0 ? N1Len : T1);
                long o2 = N2Len / Gcd(N2Len, T2 == 0 ? N2Len : T2);
                long gOrd = Gcd(o1, o2);
                BigInteger ordTauBig = ((BigInteger)(o1 / gOrd)) * o2;
                int qm1 = Math.Max(1, q - 1);
                if (ordTauBig * qm1 > 3500000) return false;
                long ordTau = (long)ordTauBig;

                // Estimate Qsz quickly before allocating huge HashSet
                BigInteger prodN = (BigInteger)N1Len * N2Len;
                if (prodN / (ordTau * qm1) > Qmax) return false;

                HashSet<long> G = new HashSet<long>();
                long gN1 = N1Len, gK = N2Len;
                long modShift = N2Len + 1;
                long gAtGN1 = -1;
                for (long i = 0; i < ordTau; i++)
                {
                    long it1 = (long)(((BigInteger)i * T1) % N1Len);
                    long it2 = (long)(((BigInteger)i * T2) % N2Len);
                    for (int j = 0; j < qm1; j++)
                    {
                        long g1 = (it1 + (long)(((BigInteger)j * c1) % N1Len)) % N1Len;
                        long g2 = (it2 + (long)(((BigInteger)j * c2) % N2Len)) % N2Len;
                        G.Add(g1 * modShift + g2);
                        gN1 = Gcd(gN1, g1);
                        if (g1 == 0) gK = Gcd(gK, g2);
                    }
                }
                N1 = (int)gN1;
                N2p = (int)gK;
                Qsz = (long)N1 * N2p;
                GammaOrder = G.Count;
                if ((BigInteger)Qsz * GammaOrder != prodN) return false;
                if (Qsz > Qmax) return false;

                long targetG1 = N1 % N1Len;
                foreach (long key in G)
                {
                    if (key / modShift == targetG1) { gAtGN1 = key % modShift; break; }
                }
                if (gAtGN1 < 0) return false;
                Delta1 = gAtGN1 % N2p;

                long g2v = Gcd(N2Len, Gcd(T2, c2));
                if (g2v == 0) g2v = N2Len;
                N2 = (int)g2v;

                long[] i2 = new long[M];
                long step2 = (N2Len - (T2 % N2Len)) % N2Len;
                for (int nu = 0; nu < M; nu++) i2[nu] = (long)(((BigInteger)step2 * nu) % N2Len);

                byte[] TR2 = EXT[D2].TR;
                byte[] T2x = new byte[2 * N2Len];
                Array.Copy(TR2, 0, T2x, 0, N2Len);
                Array.Copy(TR2, 0, T2x, N2Len, N2Len);

                Wtop = new byte[Qsz];
                for (int a = 0; a < N1; a++)
                {
                    long rowOff = (long)a * N2p;
                    for (int nu = 0; nu < M; nu++)
                    {
                        long idx = a + i1[nu];
                        if (idx >= N1Len) idx -= N1Len;
                        byte cc = NEG[TR1[idx]];
                        long s2Off = i2[nu];
                        for (int b = 0; b < N2p; b++)
                            if (T2x[s2Off + b] != cc) Wtop[rowOff + b]++;
                    }
                }
                W1 = new byte[N1];
                for (int a = 0; a < N1; a++)
                {
                    int w = 0;
                    for (int nu = 0; nu < M; nu++)
                    {
                        long idx = a + i1[nu];
                        if (idx >= N1Len) idx -= N1Len;
                        if (TR1[idx] != 0) w++;
                    }
                    W1[a] = (byte)w;
                }
                W2 = new byte[N2];
                for (int b = 0; b < N2; b++)
                {
                    int w = 0;
                    for (int nu = 0; nu < M; nu++)
                        if (T2x[b + i2[nu]] != 0) w++;
                    W2[b] = (byte)w;
                }
                return true;
            }

            public void Fill(byte[] dst, int a1, int a2)
            {
                for (int a = 0; a < N1; a++)
                {
                    int ar = a + a1;
                    long sh = a2;
                    if (ar >= N1)
                    {
                        ar -= N1;
                        sh = (a2 - Delta1 + N2p) % N2p;
                    }
                    long srcBase = (long)ar * N2p;
                    long dstBase = (long)a * N2p;
                    int first = N2p - (int)sh;
                    Array.Copy(Wtop, (int)(srcBase + sh), dst, (int)dstBase, first);
                    if (sh > 0) Array.Copy(Wtop, (int)srcBase, dst, (int)(dstBase + first), (int)sh);
                }
            }

            public int MinDist(int[] s1, int[] s2)
            {
                int L = s1.Length;
                int[] F = new int[Qsz];
                byte[] tmp = new byte[Qsz];
                for (int j = 0; j < L; j++)
                {
                    Fill(tmp, s1[j], s2[j]);
                    for (long i = 0; i < Qsz; i++) F[i] += tmp[i];
                }
                int mn = int.MaxValue;
                for (long i = 0; i < Qsz; i++) if (F[i] < mn) mn = F[i];
                if (R == 2)
                {
                    for (int e = 0; e < N1; e++)
                    {
                        int f = 0;
                        for (int j = 0; j < L; j++) f += W1[(e + s1[j]) % N1];
                        if (f < mn) mn = f;
                    }
                    for (int e = 0; e < N2; e++)
                    {
                        int f = 0;
                        for (int j = 0; j < L; j++) f += W2[(e + s2[j]) % N2];
                        if (f < mn) mn = f;
                    }
                }
                return mn;
            }
        }

        private class EngineP
        {
            public int N1p, N2pp, NC;
            public long Qp, Delta1p, N1Len, N2Len;
            public byte[] Wtop, W1, W2;

            public bool Build(int m, byte theta0, int d1, long t1, int d2, long t2, long Qmax)
            {
                N1Len = EXT[d1].N; N2Len = EXT[d2].N;
                long c1 = EXT[d1].Clog, c2 = EXT[d2].Clog;
                int u = -1;
                if (q == 2) u = 0;
                else
                {
                    byte x = 1;
                    for (int i = 0; i < q - 1; i++)
                    {
                        if (x == theta0) { u = i; break; }
                        x = MUL[x, OMEGA];
                    }
                }
                if (u < 0) return false;

                long tp1 = (long)(((BigInteger)t1 - (BigInteger)u * c1) % N1Len);
                if (tp1 < 0) tp1 += N1Len;
                long tp2 = (long)(((BigInteger)t2 - (BigInteger)u * c2) % N2Len);
                if (tp2 < 0) tp2 += N2Len;

                long o1 = N1Len / Gcd(N1Len, tp1 == 0 ? N1Len : tp1);
                long o2 = N2Len / Gcd(N2Len, tp2 == 0 ? N2Len : tp2);
                long gOrd = Gcd(o1, o2);
                BigInteger ordBig = ((BigInteger)(o1 / gOrd)) * o2;
                if (ordBig > 3500000) return false;
                long ord = (long)ordBig;

                BigInteger prodN = (BigInteger)N1Len * N2Len;
                if (prodN / ord > Qmax) return false;

                long gN1 = N1Len, gK = N2Len;
                Delta1p = -1;
                for (long i = 0; i < ord; i++)
                {
                    long g1 = (long)(((BigInteger)i * tp1) % N1Len);
                    long g2 = (long)(((BigInteger)i * tp2) % N2Len);
                    gN1 = Gcd(gN1, g1);
                    if (g1 == 0) gK = Gcd(gK, g2);
                }
                N1p = (int)gN1; N2pp = (int)gK;
                Qp = (long)N1p * N2pp;
                if ((BigInteger)Qp * ord != prodN) return false;
                if (Qp > Qmax) return false;

                long targetG1 = N1p % N1Len;
                for (long i = 0; i < ord; i++)
                {
                    long g1 = (long)(((BigInteger)i * tp1) % N1Len);
                    if (g1 == targetG1)
                    {
                        long g2 = (long)(((BigInteger)i * tp2) % N2Len);
                        Delta1p = g2 % N2pp;
                        break;
                    }
                }
                if (Delta1p < 0) return false;

                NC = (int)Gcd(N2Len, tp2 == 0 ? N2Len : tp2);
                if (NC == 0) NC = (int)N2Len;

                byte[] th = new byte[m];
                byte invT = INV[theta0];
                byte xv = 1;
                for (int nu = 0; nu < m; nu++) { th[nu] = xv; xv = MUL[xv, invT]; }

                long[] i1 = new long[m];
                long[] i2 = new long[m];
                long s1Step = (N1Len - (t1 % N1Len)) % N1Len;
                long s2Step = (N2Len - (t2 % N2Len)) % N2Len;
                for (int nu = 0; nu < m; nu++)
                {
                    i1[nu] = (long)(((BigInteger)s1Step * nu) % N1Len);
                    i2[nu] = (long)(((BigInteger)s2Step * nu) % N2Len);
                }

                byte[] T1 = EXT[d1].TR;
                byte[] T2 = EXT[d2].TR;
                byte[] T2x = new byte[2 * N2Len];
                Array.Copy(T2, 0, T2x, 0, N2Len);
                Array.Copy(T2, 0, T2x, N2Len, N2Len);

                Wtop = new byte[Qp];
                for (int a = 0; a < N1p; a++)
                {
                    long rowOff = (long)a * N2pp;
                    for (int nu = 0; nu < m; nu++)
                    {
                        long idx = a + i1[nu];
                        if (idx >= N1Len) idx -= N1Len;
                        byte cc = NEG[ADD[th[nu], T1[idx]]];
                        long s2Off = i2[nu];
                        for (int b = 0; b < N2pp; b++)
                            if (T2x[s2Off + b] != cc) Wtop[rowOff + b]++;
                    }
                }
                W1 = new byte[N1p];
                for (int a = 0; a < N1p; a++)
                {
                    int w = 0;
                    for (int nu = 0; nu < m; nu++)
                    {
                        long idx = a + i1[nu];
                        if (idx >= N1Len) idx -= N1Len;
                        if (ADD[th[nu], T1[idx]] != 0) w++;
                    }
                    W1[a] = (byte)w;
                }
                W2 = new byte[NC];
                for (int b = 0; b < NC; b++)
                {
                    int w = 0;
                    for (int nu = 0; nu < m; nu++)
                        if (ADD[th[nu], T2x[b + i2[nu]]] != 0) w++;
                    W2[b] = (byte)w;
                }
                return true;
            }

            public void Fill(byte[] dst, int a1, int a2)
            {
                for (int a = 0; a < N1p; a++)
                {
                    int ar = a + a1;
                    long sh = a2;
                    if (ar >= N1p)
                    {
                        ar -= N1p;
                        sh = (a2 - Delta1p + N2pp) % N2pp;
                    }
                    long srcBase = (long)ar * N2pp;
                    long dstBase = (long)a * N2pp;
                    int first = N2pp - (int)sh;
                    Array.Copy(Wtop, (int)(srcBase + sh), dst, (int)dstBase, first);
                    if (sh > 0) Array.Copy(Wtop, (int)srcBase, dst, (int)(dstBase + first), (int)sh);
                }
            }

            public int MinDist(int[] s1, int[] s2)
            {
                int L = s1.Length;
                int[] F = new int[Qp];
                byte[] tmp = new byte[Qp];
                for (int j = 0; j < L; j++)
                {
                    Fill(tmp, s1[j], s2[j]);
                    for (long i = 0; i < Qp; i++) F[i] += tmp[i];
                }
                int mn = int.MaxValue;
                for (long i = 0; i < Qp; i++) if (F[i] < mn) mn = F[i];
                for (int e = 0; e < N1p; e++)
                {
                    int f = 0;
                    for (int j = 0; j < L; j++) f += W1[(e + s1[j]) % N1p];
                    if (f < mn) mn = f;
                }
                for (int e = 0; e < NC; e++)
                {
                    int f = 0;
                    for (int j = 0; j < L; j++) f += W2[(e + s2[j]) % NC];
                    if (f < mn) mn = f;
                }
                return mn;
            }
        }

        private static byte[][] GenMat(int r, int m, byte alphaOrTheta, int d1, long t1, int d2, long t2, int[] s1, int[] s2)
        {
            int L = s1.Length;
            int nCols = m * L;
            List<byte[]> rows = new List<byte[]>();
            if (r == 3)
            {
                byte[] r0 = new byte[nCols];
                byte invT = INV[alphaOrTheta];
                for (int j = 0; j < L; j++)
                {
                    byte xv = 1;
                    for (int nu = 0; nu < m; nu++)
                    {
                        r0[j * m + nu] = xv;
                        xv = MUL[xv, invT];
                    }
                }
                rows.Add(r0);
            }

            int nComps = (r == 1) ? 1 : 2;
            for (int comp = 0; comp < nComps; comp++)
            {
                int d = (comp == 0) ? d1 : d2;
                long n = EXT[d].N;
                long t = (comp == 0) ? t1 : t2;
                byte[] TR = EXT[d].TR;
                int[] sArr = (comp == 0) ? s1 : s2;
                long step = (n - (t % n)) % n;
                for (int e = 0; e < d; e++)
                {
                    byte[] rw = new byte[nCols];
                    for (int j = 0; j < L; j++)
                    {
                        long s = sArr[j];
                        for (int nu = 0; nu < m; nu++)
                        {
                            long idx = (long)(((BigInteger)e + s + (BigInteger)step * nu) % n);
                            rw[j * m + nu] = TR[idx];
                        }
                    }
                    rows.Add(rw);
                }
            }
            return rows.ToArray();
        }

        private static int BruteMinDist(byte[][] G)
        {
            int k = G.Length;
            int n = G[0].Length;
            int best = int.MaxValue;
            byte[,][] RM = new byte[k, q][];
            for (int i = 0; i < k; i++)
                for (int c = 0; c < q; c++)
                {
                    RM[i, c] = new byte[n];
                    for (int x = 0; x < n; x++) RM[i, c][x] = MUL[c, G[i][x]];
                }
            byte[][] st = new byte[k + 1][];
            for (int i = 0; i <= k; i++) st[i] = new byte[n];

            for (int lead = 0; lead < k; lead++)
            {
                Array.Copy(RM[lead, 1], st[lead + 1], n);
                BruteDfs(lead + 1, k, n, st, RM, ref best);
            }
            return best;
        }

        private static void BruteDfs(int pos, int k, int n, byte[][] st, byte[,][] RM, ref int best)
        {
            if (pos == k)
            {
                int w = 0;
                byte[] v = st[k];
                for (int x = 0; x < n; x++) if (v[x] != 0) w++;
                if (w < best) best = w;
                return;
            }
            byte[] a = st[pos];
            byte[] o = st[pos + 1];
            for (int c = 0; c < q; c++)
            {
                byte[] b = RM[pos, c];
                for (int x = 0; x < n; x++) o[x] = ADD[a[x], b[x]];
                BruteDfs(pos + 1, k, n, st, RM, ref best);
            }
        }

        private static void EnsureExt(int d)
        {
            if (EXT[d] == null || !EXT[d].Ok) BuildExt(d, 450000000L);
        }

        private static List<CfgInfo> EnumerateCfgsR12(int m, int kmin, int kmax, long maxM, long Qmax)
        {
            List<CfgInfo> res = new List<CfgInfo>();
            if (m % pchar == 0) return res;

            HashSet<byte> Sm = new HashSet<byte>();
            for (int c = 1; c < q; c++) Sm.Add(PowGF((byte)c, m));

            List<CosetInfo>[] cos = new List<CosetInfo>[kmax + 1];
            for (int d = 1; d <= kmax; d++)
            {
                if (EXT[d] != null && EXT[d].Ok) cos[d] = CosetsFor(m, d);
                else cos[d] = new List<CosetInfo>();
            }

            long[] mVals = new long[kmax + 1];
            long pv = 1;
            for (int k = 1; k <= kmax; k++)
            {
                mVals[k] = (k == 1) ? 1 : (mVals[k - 1] + pv);
                if (pv <= maxM) pv *= q;
            }

            for (byte alpha = 1; alpha < q; alpha++)
            {
                byte can = alpha;
                foreach (byte s in Sm) { byte v = MUL[alpha, s]; if (v < can) can = v; }
                if (can != alpha) continue;

                int ordA = 1;
                { byte x = alpha; while (x != 1) { x = MUL[x, alpha]; ordA++; } }
                long M0 = (long)m * ordA;
                List<long> mus = new List<long>();
                for (long mu = 1; mu <= M0; mu++)
                    if (Gcd(mu, M0) == 1 && (mu % ordA) == (1 % ordA)) mus.Add(mu);
                if (mus.Count == 0) mus.Add(1);
                int gmq = (int)Gcd(m, Math.Max(1, q - 1));
                int stepSh = (q == 2) ? 1 : ((q - 1) / gmq);

                List<CosetInfo> all = new List<CosetInfo>();
                for (int d = 1; d <= kmax; d++)
                    for (int i = 0; i < cos[d].Count; i++)
                        if (cos[d][i].Alpha == alpha) all.Add(cos[d][i]);

                HashSet<string> seen = new HashSet<string>();

                for (int ia = 0; ia < all.Count; ia++)
                {
                    CosetInfo ca = all[ia];
                    if (ca.D >= kmin && ca.D <= kmax && mVals[ca.D] <= maxM)
                    {
                        string key1 = CanonPairKey(ca.D, ca.T, 0, 0, 1, mus, gmq, stepSh);
                        if (seen.Add(key1))
                        {
                            long q1 = EXT[ca.D].N / Gcd(EXT[ca.D].N, Gcd(ca.T, EXT[ca.D].Clog));
                            if (q1 <= Qmax)
                                res.Add(new CfgInfo { M = m, Alpha = alpha, R = 1, K = ca.D, D0 = ca.D, T0 = ca.T, D1 = 0, T1 = 0 });
                        }
                    }
                    for (int ib = ia + 1; ib < all.Count; ib++)
                    {
                        CosetInfo cb = all[ib];
                        int k = ca.D + cb.D;
                        if (k < kmin || k > kmax || mVals[k] > maxM) continue;
                        string key2 = CanonPairKey(ca.D, ca.T, cb.D, cb.T, 2, mus, gmq, stepSh);
                        if (!seen.Add(key2)) continue;
                        CosetInfo c0 = (ca.D <= cb.D) ? ca : cb;
                        CosetInfo c1 = (ca.D <= cb.D) ? cb : ca;
                        res.Add(new CfgInfo { M = m, Alpha = alpha, R = 2, K = k, D0 = c0.D, T0 = c0.T, D1 = c1.D, T1 = c1.T });
                    }
                }
            }
            return res;
        }

        private static List<CfgInfo> EnumerateCfgsR3(int m, int kmin, int kmax, long maxM)
        {
            List<CfgInfo> res = new List<CfgInfo>();
            if (m % pchar == 0) return res;

            List<CosetInfo>[] cos = new List<CosetInfo>[kmax + 1];
            for (int d = 1; d <= kmax; d++)
            {
                if (EXT[d] != null && EXT[d].Ok) cos[d] = CosetsFor(m, d);
                else cos[d] = new List<CosetInfo>();
            }

            long[] mVals = new long[kmax + 1];
            long pv = 1;
            for (int k = 1; k <= kmax; k++)
            {
                mVals[k] = (k == 1) ? 1 : (mVals[k - 1] + pv);
                if (pv <= maxM) pv *= q;
            }

            List<long> mus = new List<long>();
            for (long mu = 1; mu <= m; mu++) if (Gcd(mu, m) == 1) mus.Add(mu);
            if (mus.Count == 0) mus.Add(1);
            int gmq = (int)Gcd(m, Math.Max(1, q - 1));
            int stepSh = (q == 2) ? 1 : ((q - 1) / gmq);

            // Non-trivial factors of x^m - 1 (exclude x - 1, i.e., d=1, t=0)
            List<CosetInfo> nz = new List<CosetInfo>();
            for (int d = 1; d <= kmax; d++)
                for (int i = 0; i < cos[d].Count; i++)
                    if (cos[d][i].Alpha == 1 && !(cos[d][i].D == 1 && cos[d][i].T == 0))
                        nz.Add(cos[d][i]);

            HashSet<string> seen = new HashSet<string>();
            for (int ia = 0; ia < nz.Count; ia++)
            {
                CosetInfo ca = nz[ia];
                for (int ib = ia + 1; ib < nz.Count; ib++)
                {
                    CosetInfo cb = nz[ib];
                    int k = 1 + ca.D + cb.D;
                    if (k < kmin || k > kmax || mVals[k] > maxM) continue;
                    string key = CanonPairKey(ca.D, ca.T, cb.D, cb.T, 2, mus, gmq, stepSh);
                    if (!seen.Add(key)) continue;
                    CosetInfo c0 = (ca.D <= cb.D) ? ca : cb;
                    CosetInfo c1 = (ca.D <= cb.D) ? cb : ca;
                    res.Add(new CfgInfo { M = m, Alpha = 1, R = 3, K = k, D0 = c0.D, T0 = c0.T, D1 = c1.D, T1 = c1.T });
                }
            }
            return res;
        }

        private static string CanonPairKey(int d0, long t0, int d1, long t1, int cnt, List<long> mus, int gmq, int stepSh)
        {
            string best = null;
            for (int mi = 0; mi < mus.Count; mi++)
            {
                long mu = mus[mi];
                for (int shI = 0; shI < gmq; shI++)
                {
                    long sh0 = (long)(((BigInteger)shI * stepSh * EXT[d0].Clog) % EXT[d0].N);
                    long tt0 = CanonCoset(d0, (long)(((BigInteger)mu * t0 + sh0) % EXT[d0].N));
                    string s;
                    if (cnt == 1)
                    {
                        s = d0 + ":" + tt0;
                    }
                    else
                    {
                        long sh1 = (long)(((BigInteger)shI * stepSh * EXT[d1].Clog) % EXT[d1].N);
                        long tt1 = CanonCoset(d1, (long)(((BigInteger)mu * t1 + sh1) % EXT[d1].N));
                        if (d0 < d1 || (d0 == d1 && tt0 <= tt1))
                            s = d0 + ":" + tt0 + "|" + d1 + ":" + tt1;
                        else
                            s = d1 + ":" + tt1 + "|" + d0 + ":" + tt0;
                    }
                    if (best == null || string.CompareOrdinal(s, best) < 0) best = s;
                }
            }
            return best;
        }

        private static int[] ParseIntCsv(string s)
        {
            string[] tok = s.Split(',');
            int[] arr = new int[tok.Length];
            for (int i = 0; i < tok.Length; i++) arr[i] = int.Parse(tok[i]);
            return arr;
        }

        private static void WriteTableFile(string fn, int qq, int m, int r, int k, int d1, int d2, long n1, long n2p, long n2, long delta1, long t1, long t2, long alphaOrTheta, long ext1N, long ext2N, byte[] Wtop, byte[] W1, byte[] W2)
        {
            using (FileStream fs = new FileStream(fn, FileMode.Create, FileAccess.Write, FileShare.None))
            using (BinaryWriter bw = new BinaryWriter(fs))
            {
                long[] hdr = new long[16] { qq, m, r, k, d1, d2, n1, n2p, n2, delta1, t1, t2, alphaOrTheta, ext1N, ext2N, 0 };
                for (int i = 0; i < 16; i++) bw.Write(hdr[i]);
                bw.Write(Wtop);
                if (r >= 2)
                {
                    bw.Write(W1);
                    bw.Write(W2);
                }
            }
        }

        public static int Main(string[] args)
        {
            if (args.Length < 2)
            {
                Console.Error.WriteLine("Usage: AbelianGen.exe <q> <mode> ...");
                return 1;
            }
            InitField(int.Parse(args[0]));
            string mode = args[1];

            if (mode == "test")
            {
                int kmax = int.Parse(args[2]);
                int seed = int.Parse(args[3]);
                int ntests = int.Parse(args[4]);
                Random rng = new Random(seed);
                for (int d = 1; d <= kmax; d++) BuildExt(d, 5000000L);

                int bad = 0, tot = 0;
                // Test r=1 and r=2
                int tries = 0, ok12 = 0;
                while (tries < 5000 && ok12 < ntests)
                {
                    tries++;
                    int m = 3 + rng.Next(28);
                    List<CfgInfo> cf = EnumerateCfgsR12(m, 2, kmax, 400000L, 400000L);
                    if (cf.Count == 0) continue;
                    CfgInfo c = cf[rng.Next(cf.Count)];
                    if (Math.Pow(q, c.K) > 250000.0) continue;
                    Engine E = new Engine();
                    if (!E.Build(c, 500000L)) continue;
                    int L = 1 + rng.Next(3);
                    int[] s1 = new int[L];
                    int[] s2 = new int[L];
                    for (int j = 1; j < L; j++)
                    {
                        s1[j] = rng.Next(E.N1);
                        s2[j] = (E.R == 2) ? rng.Next(E.N2p) : 0;
                    }
                    int d1 = E.MinDist(s1, s2);
                    byte[][] G = GenMat(c.R, c.M, c.Alpha, c.D0, c.T0, c.D1, c.T1, s1, s2);
                    int d2 = BruteMinDist(G);
                    ok12++; tot++;
                    if (d1 != d2)
                    {
                        bad++;
                        Console.WriteLine(string.Format("MISMATCH R12 q={0} m={1} alpha={2} r={3} d=({4},{5}) eng={6} brute={7}", q, m, c.Alpha, c.R, c.D0, c.D1, d1, d2));
                    }
                }

                // Test r=3 including theta0 != 1 with theta0^m == alpha!
                int ok3 = 0; tries = 0;
                while (tries < 5000 && ok3 < ntests)
                {
                    tries++;
                    int m = 3 + rng.Next(24);
                    if (m % pchar == 0) continue;
                    List<CfgInfo> cf = EnumerateCfgsR3(m, 3, kmax, 400000L);
                    if (cf.Count == 0) continue;
                    CfgInfo c = cf[rng.Next(cf.Count)];
                    if (Math.Pow(q, c.K) > 250000.0) continue;

                    // Pick random theta0 in 1..q-1 with theta0^m == 1 if any, or scale a coset by u
                    byte theta0 = 1;
                    List<byte> unitRoots = new List<byte>();
                    for (byte th = 1; th < q; th++) if (PowGF(th, m) == 1) unitRoots.Add(th);
                    theta0 = unitRoots[rng.Next(unitRoots.Count)];
                    // Make sure (x - theta0) doesn't overlap h1,h2 (skip if d0==1 and matches theta0)
                    if (theta0 != 1)
                    {
                        int u = 0; byte xv = 1;
                        for (int i = 0; i < q - 1; i++) { if (xv == theta0) { u = i; break; } xv = MUL[xv, OMEGA]; }
                        if (c.D0 == 1 && c.T0 == (u * EXT[1].Clog) % EXT[1].N) continue;
                        if (c.D1 == 1 && c.T1 == (u * EXT[1].Clog) % EXT[1].N) continue;
                    }

                    EngineP EP = new EngineP();
                    Engine EU = new Engine();
                    CfgInfo cu = new CfgInfo { M = c.M, Alpha = 1, R = 2, K = c.D0 + c.D1, D0 = c.D0, T0 = c.T0, D1 = c.D1, T1 = c.T1 };
                    if (!EP.Build(c.M, theta0, c.D0, c.T0, c.D1, c.T1, 500000L)) continue;
                    if (!EU.Build(cu, 500000L)) continue;
                    int L = 1 + rng.Next(3);
                    int[] s1 = new int[L];
                    int[] s2 = new int[L];
                    int[] su1 = new int[L];
                    int[] su2 = new int[L];
                    for (int j = 1; j < L; j++)
                    {
                        s1[j] = rng.Next(EP.N1p);
                        s2[j] = rng.Next(EP.N2pp);
                        su1[j] = s1[j] % EU.N1;
                        long dv = (s2[j] - (long)(s1[j] / EU.N1) * EU.Delta1) % EU.N2p;
                        if (dv < 0) dv += EU.N2p;
                        su2[j] = (int)dv;
                    }
                    int dP = EP.MinDist(s1, s2);
                    int dU = EU.MinDist(su1, su2);
                    int d1 = Math.Min(dP, dU);
                    byte[][] G = GenMat(3, c.M, theta0, c.D0, c.T0, c.D1, c.T1, s1, s2);
                    int d2 = BruteMinDist(G);
                    ok3++; tot++;
                    if (d1 != d2)
                    {
                        bad++;
                        Console.WriteLine(string.Format("MISMATCH R3 q={0} m={1} th={2} d=({3},{4}) eng=({5},{6}) brute={7}", q, m, theta0, c.D0, c.D1, dP, dU, d2));
                    }
                }
                Console.WriteLine(string.Format("TEST q={0}: r12={1} r3={2} total={3} bad={4} {5}", q, ok12, ok3, tot, bad, (bad == 0 ? "ALL_OK" : "FAIL")));
                return (bad == 0) ? 0 : 1;
            }

            if (mode == "list")
            {
                int mlo = int.Parse(args[2]);
                int mhi = int.Parse(args[3]);
                int kmin = int.Parse(args[4]);
                int kmax = int.Parse(args[5]);
                long Qmax = long.Parse(args[6]);
                long maxM = long.Parse(args[7]);
                for (int d = 1; d <= kmax; d++)
                {
                    if (!BuildExt(d, 30000000L)) Console.Error.WriteLine("# ext d=" + d + " skipped (>30M)");
                }
                for (int m = mlo; m <= mhi; m++)
                {
                    if (m % pchar == 0) continue;
                    List<CfgInfo> r12 = EnumerateCfgsR12(m, kmin, kmax, maxM, Qmax);
                    for (int i = 0; i < r12.Count; i++)
                    {
                        CfgInfo c = r12[i];
                        long qEst = 0;
                        if (c.R == 1) qEst = EXT[c.D0].N / Gcd(EXT[c.D0].N, Gcd(c.T0, EXT[c.D0].Clog));
                        else
                        {
                            long n1 = EXT[c.D0].N, n2 = EXT[c.D1].N;
                            long o1 = n1 / Gcd(n1, c.T0 == 0 ? n1 : c.T0);
                            long o2 = n2 / Gcd(n2, c.T1 == 0 ? n2 : c.T1);
                            long lcm = (o1 / Gcd(o1, o2)) * o2;
                            qEst = (long)(((BigInteger)n1 * n2) / ((BigInteger)lcm * Math.Max(1, q - 1)));
                        }
                        if (qEst <= Qmax * 3)
                            Console.WriteLine(string.Format("R12 {0} {1} {2} {3} {4} {5} {6} {7} {8} {9}", q, c.M, c.Alpha, c.R, c.D0, c.T0, c.D1, c.T1, c.K, qEst));
                    }
                    List<CfgInfo> r3 = EnumerateCfgsR3(m, kmin, kmax, maxM);
                    for (int i = 0; i < r3.Count; i++)
                    {
                        CfgInfo c = r3[i];
                        long n1 = EXT[c.D0].N, n2 = EXT[c.D1].N;
                        long o1 = n1 / Gcd(n1, c.T0 == 0 ? n1 : c.T0);
                        long o2 = n2 / Gcd(n2, c.T1 == 0 ? n2 : c.T1);
                        long lcm = (o1 / Gcd(o1, o2)) * o2;
                        long qpEst = (long)(((BigInteger)n1 * n2) / lcm);
                        long quEst = qpEst / Math.Max(1, q - 1);
                        if (qpEst <= Qmax * 3)
                            Console.WriteLine(string.Format("R3 {0} {1} 1 {2} {3} {4} {5} {6} {7} {8}", q, c.M, c.D0, c.T0, c.D1, c.T1, c.K, qpEst, quEst));
                    }
                }
                return 0;
            }

            if (mode == "serve")
            {
                string line;
                while ((line = Console.ReadLine()) != null)
                {
                    line = line.Trim();
                    if (line.Length == 0) continue;
                    string[] tok = line.Split(new char[] { ' ', '\t' }, 9, StringSplitOptions.RemoveEmptyEntries);
                    if (tok.Length == 9) tok[8] = tok[8].Trim();
                    if (tok[0] == "P")
                    {
                        if (tok.Length != 9) { Console.WriteLine("ERR"); Console.Out.Flush(); continue; }
                        int m = int.Parse(tok[1]);
                        byte th0 = byte.Parse(tok[2]);
                        int d1 = int.Parse(tok[3]);
                        long t1 = long.Parse(tok[4]);
                        int d2 = int.Parse(tok[5]);
                        long t2 = long.Parse(tok[6]);
                        long Qmax = long.Parse(tok[7]);
                        string fn = tok[8];
                        EnsureExt(d1); EnsureExt(d2);
                        EngineP EP = new EngineP();
                        if (!EP.Build(m, th0, d1, t1, d2, t2, Qmax))
                        {
                            Console.WriteLine("SKIP 0"); Console.Out.Flush(); continue;
                        }
                        WriteTableFile(fn, q, m, 3, 1 + d1 + d2, d1, d2, EP.N1p, EP.N2pp, EP.NC, EP.Delta1p, t1, t2, th0, EP.N1Len, EP.N2Len, EP.Wtop, EP.W1, EP.W2);
                        Console.WriteLine("OK " + EP.Qp); Console.Out.Flush();
                    }
                    else
                    {
                        if (tok.Length != 9) { Console.WriteLine("ERR"); Console.Out.Flush(); continue; }
                        int m = int.Parse(tok[0]);
                        byte alpha = byte.Parse(tok[1]);
                        int r = int.Parse(tok[2]);
                        int d1 = int.Parse(tok[3]);
                        long t1 = long.Parse(tok[4]);
                        int d2 = int.Parse(tok[5]);
                        long t2 = long.Parse(tok[6]);
                        long Qmax = long.Parse(tok[7]);
                        string fn = tok[8];
                        EnsureExt(d1);
                        if (r == 2) EnsureExt(d2);
                        CfgInfo c = new CfgInfo { M = m, Alpha = alpha, R = r, K = d1 + ((r == 2) ? d2 : 0), D0 = d1, T0 = t1, D1 = d2, T1 = t2 };
                        Engine E = new Engine();
                        if (!E.Build(c, Qmax))
                        {
                            Console.WriteLine("SKIP 0"); Console.Out.Flush(); continue;
                        }
                        WriteTableFile(fn, q, m, r, c.K, d1, d2, E.N1, E.N2p, E.N2, E.Delta1, t1, t2, alpha, E.N1Len, E.N2Len, E.Wtop, E.W1, E.W2);
                        Console.WriteLine("OK " + E.Qsz); Console.Out.Flush();
                    }
                }
                return 0;
            }

            if (mode == "mat")
            {
                // mat <r> <m> <alpha_or_theta0> <d1> <t1> <d2> <t2> <L> <s1_csv> <s2_csv>
                int r = int.Parse(args[2]);
                int m = int.Parse(args[3]);
                byte al = byte.Parse(args[4]);
                int d1 = int.Parse(args[5]);
                long t1 = long.Parse(args[6]);
                int d2 = int.Parse(args[7]);
                long t2 = long.Parse(args[8]);
                int L = int.Parse(args[9]);
                int[] s1 = ParseIntCsv(args[10]);
                int[] s2 = ParseIntCsv(args[11]);
                EnsureExt(d1);
                if (r >= 2) EnsureExt(d2);
                byte[][] G = GenMat(r, m, al, d1, t1, d2, t2, s1, s2);
                StringBuilder sb = new StringBuilder();
                for (int i = 0; i < G.Length; i++)
                {
                    for (int j = 0; j < G[i].Length; j++)
                    {
                        if (j > 0) sb.Append(' ');
                        sb.Append(G[i][j]);
                    }
                    sb.AppendLine();
                }
                Console.Write(sb.ToString());
                return 0;
            }

            return 1;
        }
    }
}
