# Four New Best-Known Linear Codes over GF(3) and GF(4) Improving Eight Entries in `codetables.de`

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25333803.svg)](https://doi.org/10.5281/zenodo.25333803)

- **Author:** Xun Liu (Guangzhou University)
- **Date:** 2026-12-17
- **Repository:** https://github.com/LiuXiu025/linear-code-records-gf3-gf4
- **Zenodo DOI:** https://doi.org/10.5281/zenodo.25333803 (`10.5281/zenodo.25333803`)
- **License:** CC-BY-4.0 (generator matrices, datasets, and manuscript); MIT (software and verification scripts)

---

## Summary of World-Record Linear Codes

This repository archives **four mutually non-implying root best-known linear codes** over $\mathbb{F}_3$ and $\mathbb{F}_4$ that strictly improve the live lower bounds on Prof. Markus Grassl's [`codetables.de`](https://www.codetables.de/) by $+1$. Via standard puncturing and zero-padding, these four root constructions improve **eight distinct open `[n, k]` entries** in `codetables.de`:

| # | Root Code `[n, k, d]_q` | Method | `codetables.de` Live Bounds (Old LB -> New LB / UB) | $A_d$ | Dual Dist $d^\perp$ | Matrix SHA-256 (`16` hex) | Derived Corollaries (`[n, k, d]_q`) |
|---|---|---|---|---|---|---|---|
| 1 | **`[214, 10, 142]_4`** | `EigenConstX` | `141` -> **`142`** / `153` | `3255` | `2` ($B_2 = 18$) | `f3d600b91125f6e3` | None (1 cell total) |
| 2 | **`[182, 10, 120]_4`** | `AbelianR3X2` | `119` -> **`120`** / `129` | `7095` | `4` ($B_4 = 2175$) | `d5200bdee3f27dd4` | `[181, 10, 119]_4` (puncturing; old LB 118, UB 128) |
| 3 | **`[167, 11, 107]_4`** | `AbelianR2X` | `106` -> **`107`** / `116` | `4305` | `2` ($B_2 = 9$) | `9987c0e274777841` | `[165, 11, 105]_4` (old LB 104, UB 114); `[166, 11, 106]_4` (old LB 105, UB 115) |
| 4 | **`[226, 13, 129]_3`** | `AbelianR3` | `128` -> **`129`** / `140` | `1456` | `2` ($B_2 = 2$) | `cf51b1406e39822f` | `[227, 13, 129]_3` (zero-padding; old LB 128, UB 141) |

---

## Finite Field Representation Conventions

- **Ternary field $\mathbb{F}_3$ (`q = 3`):** Prime residue arithmetic $\{0, 1, 2\} \pmod 3$.
- **Quaternary field $\mathbb{F}_4$ (`q = 4`):** Defined as $\mathbb{F}_2[\omega] / (\omega^2 + \omega + 1)$, with digits encoded by $a_0 + a_1 \omega \mapsto a_0 + 2a_1$:
  - `0` -> $0$
  - `1` -> $1$
  - `2` -> $\omega$
  - `3` -> $1 + \omega = \omega^2$

---

## Quick-Start Independent Verification

### 1. Python + NumPy (Exhaustive Projective Enumeration & Krawtchouk MacWilliams Check)

Offline verification against the archived parameters in `results/verified_breakthroughs.json`:

```bash
python scripts/verify_code_independent.py --all-verified --offline
```

Verification with live HTTP lookup against `https://www.codetables.de/`:

```bash
python scripts/verify_code_independent.py --all-verified
```

Run finite-field axiom self-tests and classical code calibrations (`[11,6,5]_3`, `[6,3,4]_4`, `[10,2,9]_9`, `[[5,1,3]]_2`):

```bash
python scripts/verify_code_independent.py --calibrate
```

### 2. Magma

```bash
magma results/verify_in_magma.m
```

### 3. SageMath

```bash
sage results/verify_in_sagemath.py
```

---

## Repository Layout

- `paper/PAPER_EN.md`, `paper/paper.tex`: Full technical note and explicit generator matrices.
- `results/verified_breakthroughs.json`: Exact generator matrices, weight enumerators, dual weight enumerators, and cascade improvements for all 4 root codes.
- `results/verify_in_magma.m`: Standalone Magma verification script.
- `results/verify_in_sagemath.py`: Standalone SageMath verification script.
- `results/candidates/`: Individual candidate JSON files for the 4 root records.
- `results/independent_constructions/`: Archived independent inequivalent construction `[121, 7, 96]_9` (not claimed as a priority record; see disclosure below).
- `scripts/verify_code_independent.py`: Zero-shared-code exhaustive verifier.
- `src/`: Search engines (`AbelianGen.cs`, `CodeHunter.cs`, `run_abelian_fft.py`).
- `MANIFEST.json`: SHA-256 and byte-size manifest of all files in this archive.

---

## Priority & AI Disclosures

1. **Honest Independent Construction Disclosure (`[121, 7, 96]_9`):** During earlier sweeps, our `EigenConstX` engine independently produced a valid `[121, 7, 96]_9` code over $\mathbb{F}_9$ (`results/independent_constructions/hit_q9_n121_k7_d96_EigenConstX_0ea72e.json`, `A_96 = 5280`, `d_perp = 4`, `B_4 = 4800`, `sha256_short = f100868a6974a32b`). Novelty auditing revealed a prior public announcement of `[121, 7, 96]_9` in `eulari/codetables-linear-codes` (2026-12-14) with `A_96 = 3120`, proving the two codes are inequivalent. Strictly respecting discovery priority, `[121, 7, 96]_9` is archived solely as an inequivalent independent construction and is **not** counted among our four novel root world records.
2. **AI Disclosure:** These codes were found and verified by an autonomous AI agent (Google Antigravity) working in sessions started by the author in December 2026. The AI designed and wrote the search programs, ran the searches and the verification, carried out the comparison with codetables.de and other public sources, and wrote the technical note, this README, and the accompanying scripts. The author has not yet repeated the checks independently and has not run Magma. Because the generator matrices are given explicitly, every claim can be checked directly in Magma, SageMath, or with the included Python verifier.
