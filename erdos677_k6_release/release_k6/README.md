# On Erdős Problem 677 for Length Six: Integral Points on Four Rank-Three Cubic Curves

This repository contains the minimal, self-contained computational certificate and Lean 4 formalization accompanying the paper:

> **On Erdős Problem 677 for Length Six: Integral Points on Four Rank-Three Cubic Curves**  
> Shengzu Zhang (Lanzhou University)  
> Zenodo Archive DOI: [10.5281/zenodo.24836249](https://doi.org/10.5281/zenodo.24836249)

## Main Result

Let $M(n, 6) = \operatorname{lcm}(n+1, n+2, n+3, n+4, n+5, n+6)$. For integers $0 \le n < m$, we prove unconditionally that $M(m, 6) = M(n, 6)$ holds if and only if
$$(n, m) \in \{(3, 4),\, (5, 6),\, (13, 15)\},$$
all of which overlap ($m - n \in \{1, 2\} < 6$). In particular, Erdős Problem 677 holds unconditionally for $k = 6$.

## Reproduction Commands

Install the Python dependencies (tested with Python 3.11.5):

```bash
pip install -r requirements.txt
```

Then run the two verification commands from the repository root:

```bash
python -X utf8 certify_k6_complete.py
python -X utf8 verify_all_lean.py
```

### What Each Command Verifies

1. **`python -X utf8 certify_k6_complete.py`** (~1 minute on a desktop CPU)  
   Executes the complete unconditional certification from scratch and regenerates `k6-complete-certificate.json`:
   - Mod-20 defect classification and exact function-field differential identities;
   - Unconditional cubic-field 2-descent via the exact $S$-class-group 2-rank squeeze ($\operatorname{rank} E_r(\mathbb{Q}) = 3$, $\text{Ш}(E_r/\mathbb{Q})[2] = 0$, trivial torsion);
   - First-principles height-difference bounds (exact real-root isolation, squarefree/non-zero resultant threshold checks, duplication resultant $\operatorname{Res}(F, G) = \Delta^2$, finite $p$-adic exhaustion), exact rational doubling, interval Sylvester spectral bounds, closed-box searches, Siksek index bounds ($I \le 3$), and $p$-saturation ($p \le 11$);
   - Full verification of David (1995) Theorem 2.1 ($k = 5, D = 3$) and four-round unimodularity-verified dual-basis LLL reduction in 580-digit outward interval arithmetic backed by Python's `decimal.Decimal` (177 logarithms, 16 exponentials) and $333/106 < \pi < 355/113$;
   - Filter-free exact enumeration of all $29{,}838$ Mordell–Weil triples and exact integer bisection on $|U| \le 5000$, yielding the complete $\mathbb{Z}^2$ solution sets on all four cubic curves.

2. **`python -X utf8 verify_all_lean.py`**  
   Verifies the Lean 4 formalization of the mod-20 reduction, the four exact polynomial birational identities, and the conditional classification/disjointness bridge against the unmodified official definition `Finset.lcmInterval` with zero `sorryAx` and standard axioms `[propext, Classical.choice, Quot.sound]`, writing `lean-full-verify.log`.

   - **Pinned toolchain:** Lean `4.35.0-rc2` (`11acb17ec6b07a8f9e9173e6845197929540936b`) and Mathlib4 (`065356127b1dc0016f66b7283ce0ce2c4055aa55`).
   - **External environment setup:** Set `LEAN_WORK_DIR` (pointing to a directory containing `lean-4.35.0-rc2-*/bin/lean` and `mathlib4/`), or set `LEAN_BIN` and `MATHLIB_DIR`, or execute inside a Lake environment containing Mathlib4 (`lake env python -X utf8 verify_all_lean.py`; pass `--allow-unpinned` if verifying against a different Lean/Mathlib revision).

## Repository Contents

| File | Description |
| --- | --- |
| `certify_k6_complete.py` | Self-contained Python certification script for all four rank-3 elliptic curves and $\mathbb{Z}^2$ integral-point lists. |
| `k6-complete-certificate.json` | Machine-readable JSON certificate produced by `certify_k6_complete.py` (all bounds rounded strictly outward). |
| `LengthSixReduction.lean` | Lean 4 formalization of the mod-20 reduction, four Weierstrass birational identities, and classification bridge (`CubicIntegralClassificationSix` $\to$ `k = 6` classification and disjointness). |
| `LCMProof.lean` | Supporting Lean 4 module imported by `LengthSixReduction.lean`. |
| `formal/FormalConjecturesForMathlib/Algebra/GCDMonoid/Finset.lean` | Unmodified official `Finset.lcmInterval` definition from Formal Conjectures (Apache-2.0). |
| `verify_all_lean.py` | Standalone verification runner for the three Lean 4 modules above. |
| `requirements.txt` | Pinned Python dependencies (`sympy`, `mpmath`, `numpy`). |
| `LICENSE` | MIT License (note: `formal/.../Finset.lean` retains its original Apache-2.0 license header). |

## License

All original code and proof files in this repository are released under the MIT License (see `LICENSE`). The file `formal/FormalConjecturesForMathlib/Algebra/GCDMonoid/Finset.lean` is included unmodified under the Apache License, Version 2.0, as stated in its file header.
