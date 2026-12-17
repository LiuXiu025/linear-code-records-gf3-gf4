#!/usr/bin/env python3
"""
Abelian-Group Twisted-2D-FFT Best-Response Discovery Engine.
Uses bin/AbelianGen.exe for log-domain quotient tables and NumPy FFTs for exact
simultaneous evaluation of all |Q| block shifts per iteration.
Supports:
  - r=1 Constacyclic QT (alpha in GF(q)*, including non-mth-power alpha)
  - r=2 2-component Constacyclic QT + verified Construction X (d1 in {1,2,3}, incl. hyperovals)
  - r=3 3-component (x-1)*h1*h2 + repetition na and 2-level (na, nb) Construction X
  - Automatic Kohnert (1,1)/(2,2)/(3,3) and EigenConstX hooks on tight ties / strong subcodes
  - Zero-shared-code exact verification via verify_code_independent.verify_linear_code
"""
import argparse
import concurrent.futures
import gc
import json
import os
import re
import struct
import subprocess
import sys
import tempfile
import time
import numpy as np

BASE_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPTS_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPTS_DIR)

from audit_novelty import build_excluded_with_implications
from verify_code_independent import build_gf_tables, verify_linear_code

CACHE_DIR = os.path.join(BASE_DIR, "data", "codetables_cache")
TMP_ROOT = os.path.join(CACHE_DIR, "tmp_fft")
CAND_DIR = os.path.join(BASE_DIR, "results", "candidates")
GEN_EXE = os.path.join(BASE_DIR, "bin", "AbelianGen.exe")
HUNTER_EXE = os.path.join(BASE_DIR, "bin", "CodeHunter.exe")

MAX_N_BY_Q = {2: 256, 3: 243, 4: 256, 5: 130, 7: 100, 8: 130, 9: 130}


def build_aux_library():
    """
    Build exact verified Construction X auxiliary generator matrices G_aux
    for d1 in {1, 2, 3} over each GF(q), keeping strictly increasing deltas.
    """
    lib = {}
    for q in [2, 3, 4, 5, 7, 8, 9]:
        _, _, mul, _, _ = build_gf_tables(q)
        # d1 = 1
        d1_list = []
        for na in range(1, 6):
            G = [[1] * na]
            d1_list.append((na, G, na))
        lib[(q, 1)] = d1_list

        # d1 = 2: projective line PG(1, q) + repeats
        pts2 = [[1, 0]] + [[c, 1] for c in range(q)]
        d2_list = []
        best_d = 0
        for na in range(2, min(q + 3, 7)):
            cols = [pts2[j % len(pts2)] for j in range(na)]
            G = [[cols[j][r] for j in range(na)] for r in range(2)]
            res = verify_linear_code(q, G)
            if res["valid"] and res["d_exact"] > best_d:
                best_d = res["d_exact"]
                d2_list.append((na, G, best_d))
        lib[(q, 2)] = d2_list

        # d1 = 3: hyperovals in char 2 (q=2,4,8), conic in odd char, plus PG(2,2)
        conic = [[1, t, int(mul[t, t])] for t in range(q)] + [[0, 0, 1]]
        if q in (2, 4, 8):
            pts3 = conic + [[0, 1, 0]]
            if q == 2:
                # All 7 nonzero points of PG(2,2): na=6->d=3, na=7->d=4 (simplex)
                pts3 = conic + [[0, 1, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]
        else:
            pts3 = conic
        d3_list = []
        best_d = 0
        max_na3 = min(len(pts3), 7)
        for na in range(3, max_na3 + 1):
            cols = pts3[:na]
            G = [[cols[j][r] for j in range(na)] for r in range(3)]
            res = verify_linear_code(q, G)
            if res["valid"] and res["d_exact"] > best_d:
                best_d = res["d_exact"]
                d3_list.append((na, G, best_d))
        lib[(q, 3)] = d3_list
    return lib


class BR:
    def __init__(self, T, L, rng):
        self.T = T
        self.L = L
        self.rng = rng
        self.N1 = int(T["N1"])
        self.N2p = int(T["N2p"])
        self.N2 = int(T["N2"])
        self.D1 = int(T["Delta1"])
        self.r = int(T["r"])
        self.W = T["Wtop"]
        self.W1 = T["W1"]
        self.W2 = T["W2"]
        self.Q = self.N1 * self.N2p
        self.off = 0
        self.off2 = 0
        self.wmin = int(self.W.min())
        self.wmax = int(self.W.max())

        if self.N2p > 1 and self.D1 % self.N2p != 0:
            a = np.arange(self.N1, dtype=np.int64)[:, None]
            v = np.arange(self.N2p, dtype=np.int64)[None, :]
            ph = (a * self.D1 * v) % self.Q
            self.tw = np.exp(2j * np.pi * ph / self.Q)[:, : self.N2p // 2 + 1].copy()
            self.twc = np.conj(self.tw)
        else:
            self.tw = None
            self.twc = None

        self.Uhat = {}
        for w in range(self.wmin + 1, self.wmax + 2):
            self.Uhat[w] = self.fwd((self.W < w).astype(np.float64))
        if self.r == 2:
            self.w1min, self.w1max = int(self.W1.min()), int(self.W1.max())
            self.w2min, self.w2max = int(self.W2.min()), int(self.W2.max())
            self.U1hat = {w: np.fft.fft((self.W1 < w).astype(np.float64)) for w in range(self.w1min + 1, self.w1max + 2)}
            self.U2hat = {w: np.fft.fft((self.W2 < w).astype(np.float64)) for w in range(self.w2min + 1, self.w2max + 2)}

    def fwd(self, f):
        if self.N2p == 1:
            return np.fft.fft(f, axis=0)
        G = np.fft.rfft(f, axis=1)
        if self.tw is not None:
            G = G * self.tw
        return np.fft.fft(G, axis=0)

    def inv(self, Fh):
        if self.N2p == 1:
            return np.fft.ifft(Fh, axis=0).real
        H = np.fft.ifft(Fh, axis=0)
        if self.twc is not None:
            H = H * self.twc
        return np.fft.irfft(H, n=self.N2p, axis=1)

    def shifted(self, s1, s2):
        N1, N2p = self.N1, self.N2p
        rows = np.arange(N1) + s1
        wrap = rows >= N1
        rows = rows % N1
        if N2p == 1:
            return self.W[rows].copy()
        out = np.empty_like(self.W)
        nw = ~wrap
        if nw.any():
            out[nw] = np.roll(self.W[rows[nw]], -s2, axis=1)
        if wrap.any():
            out[wrap] = np.roll(self.W[rows[wrap]], -((s2 - self.D1) % N2p), axis=1)
        return out

    def start_empty(self):
        self.s1 = [0]
        self.s2 = [0]
        self.C = [self.shifted(0, 0)]
        self.F = self.C[0].copy()
        if self.r == 2:
            self.F1 = self.W1.copy()
            self.F2 = self.W2.copy()

    def cur_min(self):
        mn = int(self.F.min()) + self.off
        if self.r == 2:
            mn = min(mn, int(self.F1.min()) + self.off, int(self.F2.min()) + self.off2)
        return mn

    def count_below(self, c):
        cnt = int((self.F < c - self.off).sum())
        if self.r == 2:
            cnt += int((self.F1 < c - self.off).sum()) + int((self.F2 < c - self.off2).sum())
        return cnt

    def _counts_top(self, B, Ihat, c):
        S = None
        for b, Ih in Ihat.items():
            w = c - b
            if w <= self.wmin:
                continue
            w = min(w, self.wmax + 1)
            term = np.conj(Ih) * self.Uhat[w]
            S = term if S is None else (S + term)
        if S is None:
            return np.zeros((self.N1, self.N2p), dtype=np.int64)
        return np.rint(self.inv(S)).astype(np.int64)

    @staticmethod
    def _counts_1d(B, Uhat, wmin, wmax, c):
        N = len(B)
        S = None
        for b in np.unique(B):
            w = c - int(b)
            if w <= wmin:
                continue
            w = min(w, wmax + 1)
            term = np.conj(np.fft.fft((B == b).astype(np.float64))) * Uhat[w]
            S = term if S is None else (S + term)
        if S is None:
            return np.zeros(N, dtype=np.int64)
        return np.rint(np.fft.ifft(S).real).astype(np.int64)

    def current(self):
        return self.F, (self.F1 if self.r == 2 else None), (self.F2 if self.r == 2 else None)

    def without(self, j):
        B = self.F - self.C[j]
        if self.r == 2:
            B1 = self.F1 - np.roll(self.W1, -self.s1[j])
            B2 = self.F2 - np.roll(self.W2, -(self.s2[j] % self.N2))
        else:
            B1 = B2 = None
        return B, B1, B2

    def set_block(self, j, s1, s2, B, B1, B2):
        Cn = self.shifted(s1, s2)
        if j == len(self.C):
            self.C.append(Cn)
            self.s1.append(s1)
            self.s2.append(s2)
        else:
            self.C[j] = Cn
            self.s1[j] = s1
            self.s2[j] = s2
        self.F = B + Cn
        if self.r == 2:
            self.F1 = B1 + np.roll(self.W1, -s1)
            self.F2 = B2 + np.roll(self.W2, -(s2 % self.N2))

    def rebuild(self, s1, s2):
        self.start_empty()
        for j in range(1, len(s1)):
            B, B1, B2 = self.current()
            self.set_block(j, int(s1[j]), int(s2[j]), B, B1, B2)

    def counts_at(self, B, B1, B2, c, Ihat):
        lim = c - self.off - self.wmin
        if lim > int(B.min()):
            for b in np.unique(B[B < lim]):
                b = int(b)
                if b not in Ihat:
                    Ihat[b] = self.fwd((B == b).astype(np.float64))
        cnt = self._counts_top(B, Ihat, c - self.off)
        if self.r == 2:
            k1 = self._counts_1d(B1, self.U1hat, self.w1min, self.w1max, c - self.off)
            k2 = self._counts_1d(B2, self.U2hat, self.w2min, self.w2max, c - self.off2)
            cnt = cnt + k1[:, None] + k2[np.arange(self.N2p) % self.N2][None, :]
        return cnt

    def counts_for(self, B, B1, B2, cs):
        Ihat = {}
        return [self.counts_at(B, B1, B2, c, Ihat) for c in cs]

    def best_response(self, B, B1, B2, mu=0):
        Ihat = {}
        c = mu
        feas = self.counts_at(B, B1, B2, c, Ihat) == 0
        if not feas.any():
            return None
        while True:
            c += 1
            cn = self.counts_at(B, B1, B2, c, Ihat)
            ok = feas & (cn == 0)
            if ok.any():
                feas = ok
                continue
            vals = np.where(feas, cn, np.iinfo(np.int64).max)
            best = vals.min()
            idx = np.flatnonzero(vals.ravel() == best)
            pick = int(idx[self.rng.integers(len(idx))])
            return (c - 1, int(best), pick // self.N2p, pick % self.N2p, len(idx))

    def greedy_build(self, L_target, randomize=0.0):
        self.start_empty()
        for j in range(1, L_target):
            if randomize and self.rng.random() < randomize:
                s1 = int(self.rng.integers(self.N1))
                s2 = int(self.rng.integers(self.N2p))
            else:
                B, B1, B2 = self.current()
                res = self.best_response(B, B1, B2, 0)
                s1, s2 = res[2], res[3]
            B, B1, B2 = self.current()
            self.set_block(j, s1, s2, B, B1, B2)
        self.L = L_target

    def improve(self, budget, target):
        t0 = time.time()
        L = self.L
        mu = self.cur_min()
        cnt = self.count_below(mu + 1)
        bestkey = (mu, -cnt)
        beststate = (list(self.s1), list(self.s2))
        tenure = 3 * (L - 1) + 4
        tabu = {}
        steps = 0
        BIG = 10 ** 6
        while time.time() - t0 < budget and L > 1:
            steps += 1
            j = 1 + int(self.rng.integers(L - 1))
            B, B1, B2 = self.without(j)
            c0, c1 = self.counts_for(B, B1, B2, [mu, mu + 1])
            if (c1 == 0).any():
                feas = (c1 == 0)
                c = mu + 1
                while True:
                    c += 1
                    cn = self.counts_for(B, B1, B2, [c])[0]
                    ok = feas & (cn == 0)
                    if ok.any():
                        feas = ok
                        continue
                    vals = np.where(feas, cn, np.iinfo(np.int64).max)
                    b = vals.min()
                    idx = np.flatnonzero(vals.ravel() == b)
                    pick = int(idx[self.rng.integers(len(idx))])
                    break
                old = (j, self.s1[j], self.s2[j])
                self.set_block(j, pick // self.N2p, pick % self.N2p, B, B1, B2)
                mu = c - 1
                cnt = int(b)
                tabu[old] = steps + tenure
            else:
                score = c1 + BIG * c0
                score[self.s1[j], self.s2[j]] = np.iinfo(np.int64).max
                for (jj, a1, a2), exp in list(tabu.items()):
                    if exp < steps:
                        del tabu[(jj, a1, a2)]
                    elif jj == j:
                        score[a1, a2] = np.iinfo(np.int64).max
                b = score.min()
                idx = np.flatnonzero(score.ravel() == b)
                pick = int(idx[self.rng.integers(len(idx))])
                old = (j, self.s1[j], self.s2[j])
                self.set_block(j, pick // self.N2p, pick % self.N2p, B, B1, B2)
                tabu[old] = steps + tenure
                if b >= BIG:
                    mu = self.cur_min()
                    cnt = self.count_below(mu + 1)
                else:
                    cnt = int(b)
            if (mu, -cnt) > bestkey:
                bestkey = (mu, -cnt)
                beststate = (list(self.s1), list(self.s2))
                if bestkey[0] >= target:
                    break
        return bestkey, beststate, steps


class BR3:
    def __init__(self, TP, TU, rng, na=1):
        self.P = BR(TP, 1, rng)
        self.U = BR(TU, 1, rng)
        self.rng = rng
        self.L = 1
        self.N1 = self.P.N1
        self.N2p = self.P.N2p
        self.Q = self.P.Q
        a = np.arange(self.P.N1, dtype=np.int64)[:, None]
        b = np.arange(self.P.N2p, dtype=np.int64)[None, :]
        ua = a % self.U.N1
        ub = (b - (a // self.U.N1) * self.U.D1) % self.U.N2p
        self.pi = (ua * self.U.N2p + ub).ravel()
        self.set_na(na)

    def set_na(self, na):
        self.na = na
        self.nb = 0
        self.P.off = na
        self.P.off2 = na
        self.U.off = 0
        self.U.off2 = 0

    def set_nab(self, na, gb):
        self.na = na
        self.P.off = na + gb
        self.P.off2 = na
        self.U.off = gb
        self.U.off2 = 0

    def proj(self, s1, s2):
        return int(s1 % self.U.N1), int((s2 - (s1 // self.U.N1) * self.U.D1) % self.U.N2p)

    def start_empty(self):
        self.P.start_empty()
        self.U.start_empty()
        self.s1 = [0]
        self.s2 = [0]

    def cur_min(self):
        return min(self.P.cur_min(), self.U.cur_min())

    def count_below(self, c):
        return self.P.count_below(c) + self.U.count_below(c)

    def current(self):
        return ((self.P.F, self.P.F1, self.P.F2), (self.U.F, self.U.F1, self.U.F2)), None, None

    def without(self, j):
        return (self.P.without(j), self.U.without(j)), None, None

    def set_block(self, j, s1, s2, B, B1=None, B2=None):
        BP, BU = B
        u1, u2 = self.proj(s1, s2)
        self.P.set_block(j, int(s1), int(s2), *BP)
        self.U.set_block(j, u1, u2, *BU)
        if j == len(self.s1):
            self.s1.append(int(s1))
            self.s2.append(int(s2))
        else:
            self.s1[j] = int(s1)
            self.s2[j] = int(s2)

    def counts_at(self, B, c, caches):
        BP, BU = B
        cp = self.P.counts_at(*BP, c, caches[0])
        cu = self.U.counts_at(*BU, c, caches[1])
        return cp + cu.ravel()[self.pi].reshape(cp.shape)

    def counts_for(self, B, B1, B2, cs):
        caches = ({}, {})
        return [self.counts_at(B, c, caches) for c in cs]

    def lower(self, B):
        (FP, F1P, F2P), (FU, F1U, F2U) = B
        lp = min(int(FP.min()) + self.P.wmin + self.P.off, int(F1P.min()) + self.P.w1min + self.P.off, int(F2P.min()) + self.P.w2min + self.P.off2)
        lu = min(int(FU.min()) + self.U.wmin + self.U.off, int(F1U.min()) + self.U.w1min + self.U.off, int(F2U.min()) + self.U.w2min + self.U.off2)
        return min(lp, lu)

    def best_response(self, B):
        caches = ({}, {})
        c = self.lower(B)
        feas = None
        while True:
            c += 1
            cn = self.counts_at(B, c, caches)
            ok = (cn == 0) if feas is None else (feas & (cn == 0))
            if ok.any():
                feas = ok
                continue
            vals = cn if feas is None else np.where(feas, cn, np.iinfo(np.int64).max)
            best = vals.min()
            idx = np.flatnonzero(vals.ravel() == best)
            pick = int(idx[self.rng.integers(len(idx))])
            return (c - 1, int(best), pick // self.N2p, pick % self.N2p, len(idx))

    def rebuild(self, s1, s2):
        self.start_empty()
        for j in range(1, len(s1)):
            B, _, _ = self.current()
            self.set_block(j, int(s1[j]), int(s2[j]), B)

    def greedy_build(self, L_target, randomize=0.0):
        self.start_empty()
        for j in range(1, L_target):
            if randomize and self.rng.random() < randomize:
                s1 = int(self.rng.integers(self.N1))
                s2 = int(self.rng.integers(self.N2p))
            else:
                B, _, _ = self.current()
                res = self.best_response(B)
                s1, s2 = res[2], res[3]
            B, _, _ = self.current()
            self.set_block(j, s1, s2, B)
        self.L = L_target

    improve = BR.improve


class GenServer:
    def __init__(self, q, tmpdir):
        self.q = q
        self.tmpdir = tmpdir
        self.proc = subprocess.Popen(
            [GEN_EXE, str(q), "serve"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
            bufsize=1,
        )
        self.seq = 0

    def _read_table(self, fn):
        with open(fn, "rb") as f:
            hdr = struct.unpack("16q", f.read(128))
            qq, m, r, k, d1, d2, N1, N2p, N2, D1 = hdr[:10]
            Wtop = np.frombuffer(f.read(N1 * N2p), dtype=np.uint8).reshape(N1, N2p).astype(np.int16)
            W1 = W2 = None
            if r >= 2:
                W1 = np.frombuffer(f.read(N1), dtype=np.uint8).astype(np.int16)
                W2 = np.frombuffer(f.read(N2), dtype=np.uint8).astype(np.int16)
        os.remove(fn)
        return {"N1": N1, "N2p": N2p, "N2": N2, "Delta1": D1, "Wtop": Wtop, "W1": W1, "W2": W2, "r": 2 if r >= 2 else 1}

    def get_r12(self, m, alpha, r, d1, t1, d2, t2, Qmax):
        self.seq += 1
        fn = os.path.join(self.tmpdir, f"t_{os.getpid()}_{self.seq}.bin")
        self.proc.stdin.write(f"{m} {alpha} {r} {d1} {t1} {d2} {t2} {Qmax} {fn}\n")
        self.proc.stdin.flush()
        ans = self.proc.stdout.readline().split()
        if not ans or ans[0] != "OK":
            if os.path.exists(fn):
                os.remove(fn)
            return None
        return self._read_table(fn)

    def get_r3p(self, m, theta0, d1, t1, d2, t2, Qmax):
        self.seq += 1
        fn = os.path.join(self.tmpdir, f"tp_{os.getpid()}_{self.seq}.bin")
        self.proc.stdin.write(f"P {m} {theta0} {d1} {t1} {d2} {t2} {Qmax} {fn}\n")
        self.proc.stdin.flush()
        ans = self.proc.stdout.readline().split()
        if not ans or ans[0] != "OK":
            if os.path.exists(fn):
                os.remove(fn)
            return None
        return self._read_table(fn)

    def close(self):
        try:
            self.proc.stdin.close()
            self.proc.terminate()
            self.proc.wait(timeout=3)
        except Exception:
            pass


def build_base_matrix(q, r, m, alpha_or_theta, d1, t1, d2, t2, L, s1, s2):
    cmd = [
        GEN_EXE, str(q), "mat", str(r), str(m), str(alpha_or_theta),
        str(d1), str(t1), str(d2), str(t2), str(L),
        ",".join(str(x) for x in s1), ",".join(str(x) for x in s2),
    ]
    out = subprocess.run(cmd, capture_output=True, text=True, check=True).stdout
    rows = [[int(x) for x in ln.split()] for ln in out.splitlines() if ln.strip()]
    return rows


def append_constx_tail(G, na_rep, aux_G, aux_row_start):
    k = len(G)
    Gout = [list(rw) for rw in G]
    if na_rep > 0:
        for i in range(k):
            Gout[i].extend([1 if i == 0 else 0] * na_rep)
    if aux_G is not None:
        nb = len(aux_G[0])
        d1 = len(aux_G)
        for i in range(k):
            if aux_row_start <= i < aux_row_start + d1:
                Gout[i].extend(aux_G[i - aux_row_start])
            else:
                Gout[i].extend([0] * nb)
    return Gout


def save_verified_hit(res, G, method, codetables_lb, outdir=CAND_DIR):
    os.makedirs(outdir, exist_ok=True)
    q, n, k, d = res["q"], res["n"], res["k"], res["d_exact"]
    sha6 = res["sha256_short"][:6]
    fn = f"hit_q{q}_n{n}_k{k}_d{d}_{method}_{sha6}.json"
    path = os.path.join(outdir, fn)
    payload = {
        "q": q,
        "n": n,
        "k": k,
        "d": d,
        "codetables_lb_cached": codetables_lb,
        "A_d_proj": res["A_d"] // (q - 1) if q > 1 else res["A_d"],
        "A_d": res["A_d"],
        "method": method,
        "G": G,
    }
    with open(path, "w", encoding="utf-8") as f:
        json.dump(payload, f)
    return path


def run_seed_hook(q, n0, k_full, d0_expected, G, seedmode, bounds_csv, tmpdir, seedblocks=None, seconds=4):
    seed_path = os.path.join(tmpdir, f"seed_q{q}_n{n0}_k{len(G)}_{os.getpid()}.txt")
    with open(seed_path, "w", encoding="utf-8") as f:
        f.write(f"{q} {n0} {len(G)}\n")
        for row in G:
            f.write(" ".join(str(x) for x in row) + "\n")
    cmd = [
        HUNTER_EXE, "--q", str(q), "--n", str(n0), "--k", str(k_full),
        "--dtarget", "1", "--seconds", str(seconds), "--threads", "2",
        "--outdir", CAND_DIR, "--bounds", bounds_csv,
        "--seedfile", seed_path, "--seedmode", seedmode,
        "--expectedd", str(d0_expected),
    ]
    if seedblocks:
        cmd.extend(["--seedblocks", seedblocks])
    p = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace")
    if os.path.exists(seed_path):
        os.remove(seed_path)
    return [ln for ln in p.stdout.splitlines() if "[*** HIT" in ln]


def worker_process(worker_id, cfgs, aux_lib, bounds_by_q, imp_by_q, args):
    tmpdir = os.path.join(TMP_ROOT, f"w{worker_id}_{os.getpid()}")
    os.makedirs(tmpdir, exist_ok=True)
    rng = np.random.default_rng(20261217 + worker_id * 97)
    servers = {}
    hits = []
    tested = 0

    def is_novel_open(q, n, k):
        c = bounds_by_q[q].get((n, k))
        if not c or c["lb"] >= c["ub"]:
            return False
        return (c["lb"] + 1) > imp_by_q[q].get((n, k), 0)

    def get_srv(q):
        if q not in servers:
            servers[q] = GenServer(q, tmpdir)
        return servers[q]

    try:
        for cfg in cfgs:
            kind = cfg["kind"]
            q, m, k = cfg["q"], cfg["m"], cfg["k"]
            d1, t1, d2, t2 = cfg["d1"], cfg["t1"], cfg["d2"], cfg["t2"]
            nmax = MAX_N_BY_Q[q]
            cells = bounds_by_q[q]
            M_full = (q ** k - 1) // (q - 1)
            srv = get_srv(q)

            if kind == "R12":
                alpha, r = cfg["alpha"], cfg["r"]
                T = srv.get_r12(m, alpha, r, d1, t1, d2, t2, args.qmax)
                if T is None:
                    continue
                br = BR(T, 1, rng)
                tails = [(0, None, 0)]
                if r == 2 and d1 in (1, 2, 3):
                    tails.extend(aux_lib.get((q, d1), []))

                for na, aux_G, delta in tails:
                    Lmax = (nmax - na) // m
                    if Lmax < 2:
                        continue
                    if not any(is_novel_open(q, m * L + na, k) for L in range(2, Lmax + 1)):
                        continue
                    br.off = delta
                    br.start_empty()
                    br.L = 1
                    for L in range(2, Lmax + 1):
                        B, B1, B2 = br.current()
                        res = br.best_response(B, B1, B2, 0)
                        br.set_block(L - 1, res[2], res[3], B, B1, B2)
                        br.L = L
                        n = m * L + na
                        if not is_novel_open(q, n, k):
                            continue
                        tested += 1
                        c = cells[(n, k)]
                        lb, ub = c["lb"], c["ub"]
                        d = br.cur_min()
                        if d < lb - args.slack:
                            continue
                        if L >= 3 and d <= lb:
                            key, state, _ = br.improve(args.timp, lb + 1)
                            br.rebuild(state[0], state[1])
                            br.L = L
                            d = br.cur_min()
                            if d <= lb and d >= lb - 1:
                                s1_sv, s2_sv = list(br.s1), list(br.s2)
                                br.greedy_build(L, randomize=0.35)
                                key2, state2, _ = br.improve(args.timp, lb + 1)
                                if key2 > (d, -br.count_below(d + 1)):
                                    br.rebuild(state2[0], state2[1])
                                    d = br.cur_min()
                                else:
                                    br.rebuild(s1_sv, s2_sv)
                                br.L = L

                        if d > lb and d <= ub:
                            Gbase = build_base_matrix(q, r, m, alpha, d1, t1, d2, t2, L, br.s1, br.s2)
                            G = append_constx_tail(Gbase, 0, aux_G, 0)
                            vres = verify_linear_code(q, G)
                            if vres["valid"] and vres["d_exact"] > lb and vres["d_exact"] <= ub:
                                method = f"AbelianR{r}X" if na > 0 else f"AbelianR{r}"
                                hpath = save_verified_hit(vres, G, method, lb)
                                hits.append(hpath)
                                print(f"  [*** HIT ***] GF({q}) [{n},{k},{vres['d_exact']}] (LB={lb}..{ub}) Q={br.Q} via {method} -> {os.path.basename(hpath)}", flush=True)
                        elif d == lb:
                            cnt_lb = br.count_below(lb + 1)
                            # Hook 1: Kohnert (1,1)/(2,2)/(3,3) if A_d_proj <= 800
                            if cnt_lb <= 800 and M_full <= 2500000:
                                b_k = []
                                for st in (1, 2, 3):
                                    nc = cells.get((n + st, k))
                                    if nc and is_novel_open(q, n + st, k) and d + st > nc["lb"]:
                                        b_k.append(f"{n+st}:{nc['lb']}:{nc['ub']}")
                                if b_k:
                                    Gbase = build_base_matrix(q, r, m, alpha, d1, t1, d2, t2, L, br.s1, br.s2)
                                    G = append_constx_tail(Gbase, 0, aux_G, 0)
                                    khits = run_seed_hook(q, n, k, d, G, "kohnert", ",".join(b_k), tmpdir, seconds=4)
                                    hits.extend(khits)
                            # Hook 2: EigenConstX subcode extension if na == 0
                            if na == 0 and M_full <= 450000:
                                b_e = []
                                for s in (1, 2, 3, 4):
                                    nc = cells.get((n + s, k + 1))
                                    if nc and is_novel_open(q, n + s, k + 1) and d > nc["lb"]:
                                        b_e.append(f"{n+s}:{nc['lb']}:{nc['ub']}")
                                if b_e:
                                    Gbase = build_base_matrix(q, r, m, alpha, d1, t1, d2, t2, L, br.s1, br.s2)
                                    ehits = run_seed_hook(q, n, k + 1, d, Gbase, "eigen_scan", ",".join(b_e), tmpdir, seedblocks=",".join([str(m)] * L), seconds=3)
                                    hits.extend(ehits)

            elif kind == "R3":
                TU = srv.get_r12(m, 1, 2, d1, t1, d2, t2, args.qmax)
                if TU is None:
                    continue
                TP = srv.get_r3p(m, 1, d1, t1, d2, t2, args.qmax)
                if TP is None:
                    continue
                b3 = BR3(TP, TU, rng, 1)

                # 1-level na in 1..4, plus 2-level (na=1..2, nb=aux) when d1 in {1,2,3}
                configs_tail = [(na, None, 0) for na in range(1, 5)]
                if d1 in (1, 2, 3):
                    for na in (1, 2):
                        for nb_G in aux_lib.get((q, d1), []):
                            configs_tail.append((na, nb_G[1], nb_G[2]))

                for na_rep, aux_G, delta_b in configs_tail:
                    nb = len(aux_G[0]) if aux_G is not None else 0
                    Lmax = (nmax - na_rep - nb) // m
                    if Lmax < 2:
                        continue
                    if not any(is_novel_open(q, m * L + na_rep + nb, k) for L in range(2, Lmax + 1)):
                        continue
                    if nb == 0:
                        b3.set_na(na_rep)
                    else:
                        b3.set_nab(na_rep, delta_b)
                    b3.start_empty()
                    b3.L = 1
                    for L in range(2, Lmax + 1):
                        B, _, _ = b3.current()
                        res = b3.best_response(B)
                        b3.set_block(L - 1, res[2], res[3], B)
                        b3.L = L
                        n = m * L + na_rep + nb
                        if not is_novel_open(q, n, k):
                            continue
                        tested += 1
                        c = cells[(n, k)]
                        lb, ub = c["lb"], c["ub"]
                        d = min(b3.cur_min(), n)
                        if d < lb - args.slack:
                            continue
                        if L >= 3 and d <= lb:
                            key, state, _ = b3.improve(args.timp, lb + 1)
                            b3.rebuild(state[0], state[1])
                            b3.L = L
                            d = min(b3.cur_min(), n)
                        if d > lb and d <= ub:
                            Gbase = build_base_matrix(q, 3, m, 1, d1, t1, d2, t2, L, b3.s1, b3.s2)
                            G = append_constx_tail(Gbase, na_rep, aux_G, 1)
                            vres = verify_linear_code(q, G)
                            if vres["valid"] and vres["d_exact"] > lb and vres["d_exact"] <= ub:
                                method = "AbelianR3X2" if nb > 0 else "AbelianR3"
                                hpath = save_verified_hit(vres, G, method, lb)
                                hits.append(hpath)
                                print(f"  [*** HIT ***] GF({q}) [{n},{k},{vres['d_exact']}] (LB={lb}..{ub}) Qp={b3.Q} via {method} -> {os.path.basename(hpath)}", flush=True)
                        elif d == lb and b3.count_below(lb + 1) <= 800 and M_full <= 2500000:
                            b_k = []
                            for st in (1, 2, 3):
                                nc = cells.get((n + st, k))
                                if nc and is_novel_open(q, n + st, k) and d + st > nc["lb"]:
                                    b_k.append(f"{n+st}:{nc['lb']}:{nc['ub']}")
                            if b_k:
                                Gbase = build_base_matrix(q, 3, m, 1, d1, t1, d2, t2, L, b3.s1, b3.s2)
                                G = append_constx_tail(Gbase, na_rep, aux_G, 1)
                                khits = run_seed_hook(q, n, k, d, G, "kohnert", ",".join(b_k), tmpdir, seconds=4)
                                hits.extend(khits)
            gc.collect()
    finally:
        for s in servers.values():
            s.close()
        try:
            for fn in os.listdir(tmpdir):
                os.remove(os.path.join(tmpdir, fn))
            os.rmdir(tmpdir)
        except Exception:
            pass
    return {"worker": worker_id, "tested": tested, "hits": hits}


def enumerate_and_rank_configs(fields, mode, qmax, max_m, aux_lib):
    bounds_by_q = {
        q: {(c["n"], c["k"]): c for c in json.load(open(os.path.join(CACHE_DIR, f"bklc_gf{q}.json"), encoding="utf-8"))}
        for q in fields
    }
    imp_by_q = {q: build_excluded_with_implications(q, bounds_by_q[q]) for q in fields}

    def is_novel_open(q, n, k):
        c = bounds_by_q[q].get((n, k))
        return bool(c and c["lb"] < c["ub"] and (c["lb"] + 1) > imp_by_q[q].get((n, k), 0))

    by_q = {}
    for q in fields:
        nmax = MAX_N_BY_Q[q]
        kmin = 14 if q == 2 else (9 if q in (3, 4) else (7 if q == 5 else 6))
        kmax = 22 if q == 2 else (14 if q == 3 else (12 if q == 4 else (10 if q == 5 else 9)))
        mlo, mhi = 7, min(125, nmax // 2)
        p = subprocess.run([GEN_EXE, str(q), "list", str(mlo), str(mhi), str(kmin), str(kmax), str(qmax), str(max_m)], capture_output=True, text=True, check=True)
        cfgs = []
        for ln in p.stdout.splitlines():
            tok = ln.split()
            if not tok:
                continue
            kind = tok[0]
            if kind == "R12" and mode in ("both", "r12"):
                # R12 q m alpha r d1 t1 d2 t2 k qEst
                qq, m, alpha, r, d1, t1, d2, t2, k, q_est = int(tok[1]), int(tok[2]), int(tok[3]), int(tok[4]), int(tok[5]), int(tok[6]), int(tok[7]), int(tok[8]), int(tok[9]), int(tok[10])
                if q_est > qmax * 2:
                    continue
                nas = [0]
                if r == 2 and d1 in (1, 2, 3):
                    nas.extend(x[0] for x in aux_lib[(q, d1)])
                open_cnt, max_gap = 0, 0
                for na in nas:
                    for L in range(2, (nmax - na) // m + 1):
                        n = m * L + na
                        if is_novel_open(q, n, k):
                            c = bounds_by_q[q][(n, k)]
                            open_cnt += 1
                            max_gap = max(max_gap, c["ub"] - c["lb"])
                if open_cnt == 0:
                    continue
                # Score prioritizes wide-gap expanded interior regions + R2X / small-Q high-k
                sc = max_gap * 8.0 + min(open_cnt, 10) * 2.5 + k * 2.0 + (6.0 if (r == 2 and d1 <= 3) else 0.0) - q_est / 8000.0
                cfgs.append({"kind": "R12", "q": qq, "m": m, "alpha": alpha, "r": r, "d1": d1, "t1": t1, "d2": d2, "t2": t2, "k": k, "q_est": q_est, "open_cnt": open_cnt, "score": round(sc, 2)})
            elif kind == "R3" and mode in ("both", "r3"):
                # R3 q m 1 d1 t1 d2 t2 k qpEst quEst
                qq, m, _, d1, t1, d2, t2, k, qp_est, qu_est = int(tok[1]), int(tok[2]), int(tok[3]), int(tok[4]), int(tok[5]), int(tok[6]), int(tok[7]), int(tok[8]), int(tok[9]), int(tok[10])
                if qp_est > qmax:
                    continue
                nas = [1, 2, 3, 4]
                if d1 in (1, 2, 3):
                    for na in (1, 2):
                        for x in aux_lib[(q, d1)]:
                            nas.append(na + x[0])
                nas = sorted(set(nas))
                open_cnt, max_gap = 0, 0
                for ntot in nas:
                    for L in range(2, (nmax - ntot) // m + 1):
                        n = m * L + ntot
                        if is_novel_open(q, n, k):
                            c = bounds_by_q[q][(n, k)]
                            open_cnt += 1
                            max_gap = max(max_gap, c["ub"] - c["lb"])
                if open_cnt == 0:
                    continue
                sc = max_gap * 8.0 + min(open_cnt, 10) * 2.5 + k * 2.0 + (4.0 if d1 <= 3 else 0.0) - qp_est / 8000.0
                cfgs.append({"kind": "R3", "q": qq, "m": m, "d1": d1, "t1": t1, "d2": d2, "t2": t2, "k": k, "q_est": qp_est, "open_cnt": open_cnt, "score": round(sc, 2)})

        cfgs.sort(key=lambda x: (-x["score"], x["q_est"]))
        by_q[q] = cfgs
        print(f"GF({q}): {len(cfgs)} actionable Abelian-FFT configs (top: {[(c['kind'], c['m'], c['k'], c['q_est']) for c in cfgs[:4]]})", flush=True)

    interleaved = []
    idx = 0
    while True:
        added = False
        for q in fields:
            lst = by_q.get(q, [])
            if idx < len(lst):
                interleaved.append(lst[idx])
                added = True
        if not added:
            break
        idx += 1
    return interleaved, bounds_by_q, imp_by_q


def run_self_test(aux_lib):
    print("Running Abelian-FFT self-test...", flush=True)
    os.makedirs(TMP_ROOT, exist_ok=True)
    rng = np.random.default_rng(123)
    for q, m, r_want, k_lo, k_hi, aux_d1 in [
        (4, 15, 2, 4, 6, True),
        (4, 11, 1, 5, 5, False),
        (3, 13, 3, 4, 8, True),
        (8, 9, 2, 4, 6, True),
        (2, 15, 3, 5, 10, True),
    ]:
        srv = GenServer(q, TMP_ROOT)
        try:
            out = subprocess.run([GEN_EXE, str(q), "list", str(m), str(m), str(k_lo), str(k_hi), "50000", "200000"], capture_output=True, text=True, check=True).stdout.splitlines()
            L = 3
            if r_want in (1, 2):
                cands = [l for l in out if l.startswith("R12") and int(l.split()[4]) == r_want]
                assert cands, f"No R12 config for q={q}, m={m}, r={r_want}"
                r12_ln = cands[0].split()
                mm, alpha, r, d1, t1, d2, t2 = int(r12_ln[2]), int(r12_ln[3]), int(r12_ln[4]), int(r12_ln[5]), int(r12_ln[6]), int(r12_ln[7]), int(r12_ln[8])
                T = srv.get_r12(mm, alpha, r, d1, t1, d2, t2, 50000)
                assert T is not None
                br = BR(T, 1, rng)
                aux = aux_lib[(q, d1)][-1] if (aux_d1 and r == 2 and d1 in (1, 2, 3)) else (0, None, 0)
                br.off = aux[2]
                br.greedy_build(L)
                key, state, _ = br.improve(0.4, 999)
                br.rebuild(state[0], state[1])
                G = append_constx_tail(build_base_matrix(q, r, mm, alpha, d1, t1, d2, t2, L, br.s1, br.s2), 0, aux[1], 0)
                vres = verify_linear_code(q, G)
                assert vres["valid"] and vres["d_exact"] >= br.cur_min(), (q, r, vres["d_exact"], br.cur_min())
                print(f"  PASS R{r} GF({q}) [{len(G[0])},{len(G)},{vres['d_exact']}] BR_lb={br.cur_min()} MacWilliams=OK")
            else:
                cands = [l for l in out if l.startswith("R3")]
                assert cands, f"No R3 config for q={q}, m={m}"
                r3_ln = cands[0].split()
                mm, d1, t1, d2, t2 = int(r3_ln[2]), int(r3_ln[4]), int(r3_ln[5]), int(r3_ln[6]), int(r3_ln[7])
                TU = srv.get_r12(mm, 1, 2, d1, t1, d2, t2, 50000)
                TP = srv.get_r3p(mm, 1, d1, t1, d2, t2, 50000)
                assert TU is not None and TP is not None
                b3 = BR3(TP, TU, rng, 1)
                na = 2
                aux = aux_lib[(q, d1)][0] if (aux_d1 and d1 in (1, 2, 3)) else (0, None, 0)
                b3.set_nab(na, aux[2]) if aux[1] is not None else b3.set_na(na)
                b3.greedy_build(L)
                key, state, _ = b3.improve(0.4, 999)
                b3.rebuild(state[0], state[1])
                G = append_constx_tail(build_base_matrix(q, 3, mm, 1, d1, t1, d2, t2, L, b3.s1, b3.s2), na, aux[1], 1)
                vres = verify_linear_code(q, G)
                assert vres["valid"] and vres["d_exact"] >= b3.cur_min(), (q, r_want, vres["d_exact"], b3.cur_min())
                print(f"  PASS R3 GF({q}) [{len(G[0])},{len(G)},{vres['d_exact']}] BR3_lb={b3.cur_min()} MacWilliams=OK")
        finally:
            srv.close()
    print("Self-test PASSED!")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--fields", type=str, default="4,3")
    parser.add_argument("--mode", choices=["both", "r12", "r3"], default="both")
    parser.add_argument("--qmax", type=int, default=85000)
    parser.add_argument("--max-m", type=int, default=5600000)
    parser.add_argument("--timp", type=float, default=3.5)
    parser.add_argument("--slack", type=int, default=2)
    parser.add_argument("--workers", type=int, default=10)
    parser.add_argument("--slice-start", type=int, default=0)
    parser.add_argument("--max-configs", type=int, default=260)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()

    aux_lib = build_aux_library()
    if args.self_test:
        run_self_test(aux_lib)
        return

    os.makedirs(TMP_ROOT, exist_ok=True)
    os.makedirs(CAND_DIR, exist_ok=True)
    fields = [int(x) for x in args.fields.split(",")]
    cfgs, bounds_by_q, imp_by_q = enumerate_and_rank_configs(fields, args.mode, args.qmax, args.max_m, aux_lib)
    batch = cfgs[args.slice_start : args.slice_start + args.max_configs]
    print(f"Launching Abelian-FFT campaign: {len(batch)}/{len(cfgs)} configs (slice {args.slice_start}..{args.slice_start+len(batch)}), workers={args.workers}, timp={args.timp}s", flush=True)

    buckets = [[] for _ in range(args.workers)]
    for i, c in enumerate(batch):
        buckets[i % args.workers].append(c)

    t0 = time.time()
    all_hits = []
    tot_tested = 0
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = [
            ex.submit(worker_process, wid, buckets[wid], aux_lib, bounds_by_q, imp_by_q, args)
            for wid in range(args.workers) if buckets[wid]
        ]
        for fut in concurrent.futures.as_completed(futs):
            res = fut.result()
            tot_tested += res["tested"]
            all_hits.extend(res["hits"])
            print(f"[Worker {res['worker']} done] tested={res['tested']} hits={len(res['hits'])}", flush=True)

    print(f"\nAbelian-FFT campaign done in {time.time()-t0:.1f}s: tested={tot_tested}, new_hits={len(all_hits)}", flush=True)


if __name__ == "__main__":
    main()
