# On Erdős Problem 677 for Length Six: Integral Points on Four Rank-Three Cubic Curves

**Author:** Shengzu Zhang (Lanzhou University)  
**Zenodo Archive DOI:** [10.5281/zenodo.24836249](https://doi.org/10.5281/zenodo.24836249)

## Overview

Let $M(n, 6) = \operatorname{lcm}(n+1, n+2, n+3, n+4, n+5, n+6)$. This repository contains the manuscript, unconditional computational certificate, and Lean 4 formalization proving that for integers $0 \le n < m$,

$$M(m, 6) = M(n, 6) \iff (n, m) \in \{(3, 4),\, (5, 6),\, (13, 15)\}.$$

Since every solution overlaps ($m - n < 6$), **Erdős Problem 677 holds unconditionally for $k = 6$**. The proof reduces the problem to determining all $\mathbb{Z}^2$ integral points on four rank-3 elliptic cubic curves via unconditional cubic-field 2-descent, elliptic logarithms (David's theorem and 580-digit `Decimal` outward interval LLL reduction), and Lean 4 formal verification.

## Repository Structure

- [`erdos677_k6_release/paper/`](./erdos677_k6_release/paper/) — Manuscript LaTeX source (`erdos677_k6.tex`, `references.bib`) and compiled PDF (`erdos677_k6.pdf`).
- [`erdos677_k6_release/release_k6/`](./erdos677_k6_release/release_k6/) — Minimal self-contained reproducibility package (Python certification script, JSON certificate, Lean 4 formalization, and verification runner). See [`erdos677_k6_release/release_k6/README.md`](./erdos677_k6_release/release_k6/README.md) for full details and Lean toolchain setup.

## Quick Verification

```bash
cd erdos677_k6_release/release_k6
pip install -r requirements.txt
python -X utf8 certify_k6_complete.py
python -X utf8 verify_all_lean.py
```

## License

Original code and formalization files are released under the MIT License (see [`erdos677_k6_release/release_k6/LICENSE`](./erdos677_k6_release/release_k6/LICENSE)). The unmodified `Finset.lean` file from Formal Conjectures retains its original Apache-2.0 license.
