# The VC dimension of autoregressive linear thresholds at every horizon

A linear threshold reads the last `d` bits of a sequence and appends the next one:

    z_t = 1 if w_1 z_{t-1} + ... + w_d z_{t-d} >= 1, and 0 otherwise.

It starts from a prompt of `d` bits and runs for `T` steps. The output is the last bit `z_T`. How many labelled prompts
are needed to learn the weights `w` from the outputs alone? The answer is governed by the VC dimension `VC(d,T)`.

Doron-Arad, Mehalel and Mossel ([arXiv:2610.36970](https://arxiv.org/abs/2610.36970)) proved that `VC(d,T)` has order
`d^2` for `T >= d^2`. This repository contains a paper on all `T` and formal proofs of its theorems in Lean 4.

For all `d, T >= 1` and `S = min(T, d^2)`, with absolute constants `c, C > 0`,

    c d sqrt(S) log(2 min(S, d^2/S))  <=  VC(d,T)  <=  C min(d sqrt(T log(2T) log(2d)), d^2).

Up to logarithmic factors the VC dimension grows like `d sqrt(T)` until it reaches `d^2`. Its exact order is

- `d T` for `T <= sqrt(log d)`,
- `d sqrt(T log(T) log(d))` for `(log(2d))^(1+ε) <= T <= d^(2-ε)` with any fixed `ε > 0`.

The paper also has a version for weights with `b` bits, and a simple program for moderate sizes, which gives for example
`VC(10^4, 100) >= 21156`.

## Contents

- [paper/main.pdf](paper/main.pdf): the paper, with its LaTeX source next to it. It is also on Zenodo, [doi:10.5281/zenodo.25756432](https://doi.org/10.5281/zenodo.25756432).
- [lean](lean): the formal proofs. The model is defined in [lean/Threshold/Model.lean](lean/Threshold/Model.lean), and
  the theorems are in [lean/Threshold/Main.lean](lean/Threshold/Main.lean). The folder `Upper` proves the upper bound,
  `Lower` the lower bound for all `d` and `T` (Appendices A, C and E), and `Short` the lower bounds for short runs (Appendix D).

| Result in the paper | Name in the code |
|---|---|
| Theorem 1, bounds for all `d` and `T` | `Threshold.vc_lower`, `Threshold.vc_upper` |
| Theorem 1(a) | `Threshold.vc_order` |
| Theorem 1(b) | `Threshold.vc_short` |
| Theorem 1, upper bound for real weights | `Threshold.real_upper` |
| Theorem 2 | `Threshold.grid_bounds` |

The lower bounds in Propositions 5, 10 and 22 have short proofs in the paper and are not part of the code.

## Checking the proofs

Install [Lean](https://lean-lang.org/install/) and run

    lake exe cache get
    lake build

The versions of Lean and Mathlib are fixed in `lean-toolchain` and `lake-manifest.json`. To see which axioms a theorem
uses, put the following lines into a file `Check.lean` and run `lake env lean Check.lean`:

    import Threshold
    #print axioms Threshold.vc_order

## Citation

    @misc{lin26thresholds,
      author = {Zexin Lin},
      title  = {The {VC} Dimension of Autoregressive Linear Thresholds at Every Horizon},
      year   = {2026},
      doi    = {10.5281/zenodo.25756432}
    }

The paper is available under CC BY 4.0 and the code under the MIT License.
