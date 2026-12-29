<div align="center">

# The Permutation Coboundary Constant of the Complete Complex Is k/3 for Every k ≥ 4 — Lean proofs

[![Lean proof check](https://github.com/dicipler-pixel/coboundary-k3-lean/actions/workflows/build.yml/badge.svg)](https://github.com/dicipler-pixel/coboundary-k3-lean/actions/workflows/build.yml)
![Lean](https://img.shields.io/badge/Lean-v4.35.0-blue)
![Theorems](https://img.shields.io/badge/theorems-125-2EA043)
![sorry](https://img.shields.io/badge/sorry-0-2EA043)
![Code: MIT](https://img.shields.io/badge/code-MIT-lightgrey)
![Text: CC BY 4.0](https://img.shields.io/badge/text-CC%20BY%204.0-lightgrey)
[![Paper DOI](https://img.shields.io/badge/paper-10.5281%2Fzenodo.22090958-blue)](https://doi.org/10.5281/zenodo.22090958)

Jeromie Beasley

</div>

---

## The idea in one line

Chapman and Lubotzky prove `h₁(K_k, Sym) ≥ k/3`. The paper shows the bound is attained for every
`k ≥ 4`, and this repository proves `h₁(K_k) = k/3` with `Sym(3)` coefficients for every `k ≥ 3`
(`h1_eq_all`). For `k = 4, …, 8` there are explicit `Sym(3)` cochains. Each witness gives an equality only if its gauge
minimum is the true minimum over every gauge. Lean now checks that exhaustively, so each
`N/D = k/3` is a kernel-checked fact rather than a program's output.

Lean also defines the constant itself: `gaugeDist α` is the minimum cost over every `Sym(3)`
gauge (zero exactly on coboundaries), and `h1 k` is the infimum of `N/D` over every
non-coboundary `Sym(3)` cochain on `K_k`. The witnesses give `h1 k ≤ k/3`, the star-gauge
double count gives `k/3 ≤ h1 k`, and together `h1 k = k/3` for `k = 4, …, 8`. Balanced
replication of the `k = 4` witness extends this to every multiple of four: `h1 (4q) = 4q/3` for
every `q ≥ 1`. Every other `k ≥ 3` is a multiple of an odd number `2t + 1 ≥ 3`, and Kozlov's
staircase cochains on `2t + 1` vertices, replicated in the same way, give `h1 k = k/3` there.

## What is proved

| Paper | Result | Theorem |
| :--- | :--- | :--- |
| Theorem 4, `k = 4` | Witness: defect `N = 8`; every gauge costs `≥ 6`; `6` attained; `N/D = 4/3` | `witness_k4` |
| Theorem 4, `k = 5` | `N = 10`, `D = 6`, `N/D = 5/3` | `witness_k5` |
| Theorem 4, `k = 6` | `N = 36`, `D = 18`, `N/D = 2` | `witness_k6` |
| Theorem 4, `k = 7` | `N = 28`, `D = 12`, `N/D = 7/3` | `witness_k7` |
| Theorem 4, `k = 8` | `N = 72`, `D = 27`, `N/D = 8/3`; the residual has twelve transpositions and one 3-cycle | `witness_k8` |
| Theorem 4 (proof) | Exhausting gauges with `β(0) = 1` loses nothing: a constant right factor conjugates every edge term, and the Hamming count is conjugation-invariant | `moved_conj`, `cost_mul_const`, `gauge_lower`, `gauge_lower'`, `gauge_lower_bb` |
| Sec. 3.3, Sec. 6 | The branch-and-bound search used for `k = 6, 7, 8` is sound: once the cost of the assigned edges reaches `D`, every completion does | `pcost_mono`, `search_sound`, `search_step`, `search_split`, `pcost_ofFn` |
| Prop. 5 | Around the `k = 4` witness triangle the three distinct transpositions compose to a transposition (`t₁₂ t₀₂ t₀₁⁻¹`), while each adjacent product is a 3-cycle | `k4_mechanism` |
| Theorem 4 | `h₁(K_k) = k/3` for `k = 4, …, 8`: the coboundary constant, defined as the infimum of `N/D` over every `Sym(3)`-valued non-coboundary, equals `k/3` | `h1_eq_k4`, `h1_eq_k5`, `h1_eq_k6`, `h1_eq_k7`, `h1_eq_k8`, `h1_eq_k_div_three` |
| Theorem 4, upper half | `h₁(K_k) ≤ k/3` from each witness, whose gauge distance is exactly `D` | `h1_le_k4` … `h1_le_k8`, `gaugeDist_w4` … `gaugeDist_w8`, `h1_le_of_pos` |
| Prop. 1 (lower half) | The star gauges cost `3N` in total, so `k · D ≤ 3N` for every cochain and `k/3 ≤ h₁(K_k)` whenever a non-coboundary exists | `star_gauge_sum`, `gaugeDist_mul_le`, `k_div_three_le_h1` |
| Definitions | `gaugeDist` is the minimum gauge cost, attained, and zero exactly on coboundaries; `h1` is the infimum of `N/D` over non-coboundaries, and is `≥ 0` | `gaugeDist_le`, `exists_cost_eq_gaugeDist`, `le_gaugeDist`, `gaugeDist_eq_zero_iff`, `cost_eq_zero_iff`, `h1_nonneg` |
| Lemma 6 | Balanced replication on `K_{kq}`, for every cochain, every `k` and every `q`: the defect is multiplied by `q³`, a gauge constant on clusters costs `q²` times its seed cost, and every gauge costs at least `q²` times the seed minimum (a finite count over the `q^k` sections) | `rep_defect`, `rep_attain`, `rep_lower` |
| Corollary 7 | The replicated `k = 4` seed has `N = 8q³` and gauge distance exactly `6q²`, so `h₁(K_{4q}) = 4q/3` for every `q ≥ 1` | `rep_seed`, `gaugeDist_rep_seed`, `h1_eq_four_mul` |
| Theorem 8 (Layer 7) | Kozlov's staircase seeds (arXiv:1610.07136, partition `(t, …, 1)`) on `K_{2t+1}`: gauge distance exactly `t(t+1)` (parity retraction, then cut-minimality by induction on `t`) and `3N = (2t+1)D`; any seed with `3N = mD` replicates to `h₁(K_{mq}) = mq/3`; so `h₁(K_k) = k/3` for every `k ≥ 3` (in particular every `k ≥ 4`) | `stair_cost_ge`, `st_cutF_ge`, `stair_gaugeDist`, `st_tri`, `stair_defect_mul`, `h1_mul_of_seed`, `h1_stair_mul`, `h1_eq_all`, `h1_eq_k_div_three_ge_four` |
| Theorem 13 | `⟨e_{πi}−e_i, e_{πj}−e_j⟩ = 2[i=j] − [πi=j] − [πj=i]`: these inner products are the entries of `2I − A`, the Laplacian of the cycle graph of `π`, so the Gram matrix normalised by `½` is half that Laplacian; and the identity `2 − 2cos 2x = 4 sin² x` that rewrites the cycle eigenvalues (the eigenvalues themselves are cited) | `delta_prod`, `disp_gram`, `cycle_laplacian_eigen` |

The witnesses are in [`CoboundaryK3/Basic.lean`](CoboundaryK3/Basic.lean); the constant, its
definition and both bounds are in [`CoboundaryK3/Constant.lean`](CoboundaryK3/Constant.lean),
which uses only the five witness theorems, not their exhaustions. Replication and the value at every
multiple of four are in [`CoboundaryK3/Replication.lean`](CoboundaryK3/Replication.lean); the staircase seeds and every `k ≥ 3` are in [`CoboundaryK3/Staircase.lean`](CoboundaryK3/Staircase.lean). The exhaustions run in the
Lean kernel (`decide +kernel`), not in compiled code: no `native_decide`, and the axiom audit
still passes. For `k = 6`, `7` and `8` the search is split by the gauge on the first vertices
(6, 36 and 216 kernel-checked leaves), and the pieces are assembled by `search_split`. The full
check takes about twenty minutes. What is not proved is in [`LIMITATIONS.md`](LIMITATIONS.md).

The 309 `k = 6`, `7` and `8` pieces (leaves, nodes and roots) are machine-made by
[`scripts/gen_search_pieces.py`](scripts/gen_search_pieces.py): run it to print them,
`--write` to regenerate them in `Basic.lean`, and `--check` to confirm the file holds exactly
the generated text. The proof check runs `--check` first, so a hand edit to a piece fails CI.

## How it is checked

Every push runs [the proof check](.github/workflows/build.yml): build against Lean v4.35.0 and
Mathlib v4.35.0, independent replay in Lean's kernel checker, an axiom audit (only `propext`,
`Classical.choice`, `Quot.sound`), and three deliberately false statements that must fail.

## The statement, and the independent comparison

[`Challenge.lean`](Challenge.lean) is the one file a reader needs to audit. It imports Mathlib
only, defines the cochain, its triangle defect, the gauge distance and the constant `h1` (copied
word for word from the library), and states three theorems without proof:

| Statement | Lean name |
| :-- | :-- |
| The gauge distance is zero exactly on coboundaries | `gaugeDist_eq_zero_iff` |
| The star bound `k · D ≤ 3 · N` (Chapman–Lubotzky, Proposition 3.2) | `gaugeDist_mul_le` |
| `h₁(K_k) = k/3` for every `k ≥ 3` | `h1_eq_all` |

[`Solution.lean`](Solution.lean) imports the library, which proves the same three names. On every
push the toolchain's `lake comparator` ([`scripts/verify-comparator.sh`](scripts/verify-comparator.sh),
configured by [`comparator.json`](comparator.json)) confirms that each proved theorem has exactly
the statement in `Challenge.lean`, rests only on the three standard axioms, and replays in two
independently written kernels (nanoda and con-ron). Lean checks the proofs; no machine checks
that `Challenge.lean` says what the paper means, which is why that file is kept short.

The layout follows the [Palomar registry](https://palomar-registry.org/) template, and
[`formalization.yaml`](formalization.yaml) holds the metadata it asks for: sources, scope, what is
not formalized, how AI was used, and the review status. Submissions go to
https://submit.palomar-registry.org/. Every Lean file uses Lean's module system, as the registry
requires. [Tau Ceti](https://github.com/TauCetiProject/TauCeti) contains a later formalization of the
same theorem (`TauCeti.h1_complete_movedNorm_fin_three`), written from a roadmap by the same author and
citing this repository; it also proves the all-degree and cross-degree statements that this
repository does not. No human mathematician other than the author has reviewed the paper or the statements.

## The paper

*The Permutation Coboundary Constant of the Complete Complex Is k/3 for Every k ≥ 4*, Jeromie
Beasley, version 7 (8 October 2026), DOI
[10.5281/zenodo.23245792](https://doi.org/10.5281/zenodo.23245792). The concept DOI
[10.5281/zenodo.22090958](https://doi.org/10.5281/zenodo.22090958) always opens the newest version.
This repository formalizes `h1 k = k/3` for every `k ≥ 3` in the `Sym(3)` counting convention (`h1_eq_all`): the witnesses for `k = 4, …, 8`, balanced replication, and Kozlov's staircase seeds. The paper's Theorem 8 is the `k ≥ 4` statement (`h1_eq_k_div_three_ge_four`); the Lean proof `h1_eq_all` also covers `k = 3`. What is not formalized is listed in [`LIMITATIONS.md`](LIMITATIONS.md). The paper's Proposition 1 is Chapman–Lubotzky's
Proposition 3.2 in [2].

## References

1. M. Chapman and A. Lubotzky, *Stability of homomorphisms, coverings and cocycles I: equivalence*,
   Eur. J. Math. **11** (2025), art. 13. [arXiv:2310.17474](https://arxiv.org/abs/2310.17474)
2. M. Chapman and A. Lubotzky, *Stability of homomorphisms, coverings and cocycles II: examples,
   applications and open problems*, Adv. Math. **463** (2025), 110117.
   [arXiv:2311.06706](https://arxiv.org/abs/2311.06706)
3. D. N. Kozlov, *The first Cheeger constant of a simplex*, Graphs Combin. **33** (2017), no. 6,
   1543–1564. [arXiv:1610.07136](https://arxiv.org/abs/1610.07136)
4. R. Meshulam and N. Wallach, *Homological connectivity of random k-dimensional complexes*,
   Random Structures Algorithms **34** (2009), 408–417.
   [arXiv:math/0609773](https://arxiv.org/abs/math/0609773)

## Licence

Copyright (c) 2026 Jeromie Beasley. Code and proofs: [MIT](LICENSE). Written text:
[CC BY 4.0](LICENSE-CC-BY-4.0.md). Two scripts copied from Palomar's template: Apache 2.0. See [`LICENSING.md`](LICENSING.md). Citation metadata is in
[`CITATION.cff`](CITATION.cff); how AI tools were used is stated in [`AI_USE.md`](AI_USE.md).
