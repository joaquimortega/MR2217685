# Formalization of Ortega-Cerdà–Schuster–Varolin, *Interpolation and sampling hypersurfaces for the Bargmann-Fock space in higher dimensions* (2006)

A Lean 4 / Mathlib formalization of

> J. Ortega-Cerdà, A. Schuster, D. Varolin, *Interpolation and sampling hypersurfaces for the Bargmann-Fock space in higher dimensions*, Math. Ann. **335** (2006), 79–107. MR2217685.

Page numbers are those of the journal. The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

`φ` is a weight on `ℂⁿ` with `m ω ≤ √-1∂∂̄φ ≤ M ω`, `0 < m`, and `W = {T = 0}` is a uniformly flat smooth hypersurface. `W` is *interpolating* if every holomorphic `f` on `W` with
`∫_W |f|^p e^{-pφ} < ∞` extends to an entire `F` with `∫ |F|^p e^{-pφ} < ∞`, and *sampling* if the two norms are equivalent on the entire functions with finite norm. `D⁺(W)`, `D⁻(W)` are the densities of p. 81.

| Paper | Lean (namespace `FH`) |
|---|---|
| **Theorem 1**: `D⁺(W) < 1` implies interpolation | `theorem1`; quantitative form `exists_extension` |
| **Theorem 2**: `D⁻(W) > 1` implies sampling | `theorem2`; quantitative form `exists_sampling_constant` |
| **Theorems 3 and 4**, corrected: sequences on parallel lines in `ℂ²` | `theorem3`, `theorem4` |
| Theorem 4 fails with the constant printed in (10) | `theorem4_printed_constant_false` |
| Propositions 3.1 (as sets) and 3.2: tubes, uniform graphs, area bounds | `infDist_lt_iff`, `exists_graph`, `area_ball_le` |
| Inequality (8) and Corollary 6.2 | `trace_submean`, `lintegral_area_le` |
| Lemma 4.2 (the singularity), Proposition 5.1 (local extension) | `singularity_bounds`, `eq_zero_of_integrableOn`, `exists_local_extension` |
| `√-1∂∂̄ log\|T\|` for families of parallel lines | `integral_log_norm_mul_levi_one`, `integral_log_norm_mul_levi_two` |
| Section 4: the Lelong–Poincaré formula with the area of `W`; formula (3) (`n ≥ 2`) and Proposition 4.1 (the Newton potential) | `lelongPoincare`, `prop41`, `prop41_levi` |
| Section 6: **Lemmas 6.3–6.10**, with the corrected `K*(W,φ)`: weak limits, Beurling's compactness argument, sampling sequences in `W` (6.7 for uniformly flat `V`) | `lemma63`, `lemma64`, `lemma65`, `lemma66`, `lemma67`, `lemma68`, `lemma69`, `lemma610` |
| The **Claim of p. 104** on products of sequences: sampling for `0 < p ≤ ∞`, interpolation for `1 ≤ p ≤ ∞` (sequences not empty) | `claim_sampling`, `claim_interpolating` |
| The condition `D⁻(W) > 1` of Theorem 2 is **not necessary** for sampling (`n = 2`, general weights) | `lowerDensity_not_necessary` |
| Hörmander's theorem on `ℂⁿ`, smooth weights (quoted in the paper) | `hormander`; localised form `exists_localized_solution` |

* Theorems 1–4 are proved for **all `0 < p ≤ ∞`**. In the paper `1 ≤ p < 2` in Theorem 1 depends on an estimate for `∂̄` that is not available there.
* The quantitative forms need the density condition **at one scale `r` only**, and the constants depend only on `n, m, M, ε, r, c, p`.

All definitions used in these statements are in [`FockHypersurfaces/Defs.lean`](FockHypersurfaces/Defs.lean), which imports only Mathlib.

**Not formalized**: the remarks on the literature and the example on p. 105; the smooth structure of the tube in Proposition 3.1; the geometric interpretation of `Υ_W` as an average number of intersections with lines (p. 81); the formula for `Υ_W(z,r)` itself as an average over `W ∩ B(z,r)`, which follows from `lelongPoincare`.
The results of Sections 4, 6 and 7 in `FockHypersurfaces/Omitted/` are not used by the proofs of Theorems 1–4.

## How the proof differs from the paper

* **Division by `T`.** The local extensions are patched to a smooth `F` with `∂̄F = T g`, `g` smooth; then `F - T u` with `∂̄u = g` is the extension. Only smooth weights appear, not the singular weight `φ + log|T| - …`.
* **All `p` at once.** The canonical solution of `∂̄u = g` satisfies `L²` estimates localised around every point with exponential decay. This replaces the theorem of Berndtsson quoted in the paper.
* **Sampling by the maximum principle.** If an entire function vanishes on `W`, a regularisation of `log|F| - φ` has positive Levi form in some direction at every point, so it has no maximum. This replaces Lemmas 6.3–6.7;
  the case `p < ∞` follows from `p = ∞` with Gaussian factors.
* **The Claim of p. 104 without necessary conditions.** The paper uses the necessity of the density conditions in one variable. Here the products are treated directly; for interpolation, with a discrete reproducing formula in `ℂ` (`exists_reproducing`).

## What the formalization found

Theorems 1 and 2 are correct; Theorems 3 and 4 are not correct as printed. [`NOTEBOOK.md`](NOTEBOOK.md) has 36 entries; the main ones:

- **Theorem 4 is false as printed** (N-28): condition (10) is off by a factor 2. Theorems 3 and 4 also need hypotheses that are uniform over the lines (N-29).
- **The proof of Lemma 6.7 is not valid** (N-23): the direction of large density depends on the ball, and `Υ_W(v,v)` averages over all parallel lines. The lemma is true.
- **Theorem 1** (N-13 to N-16): `∂̄F` vanishes on `W`, not on a neighbourhood of `W`.
- **Graphs of polynomials** are not always uniformly flat if `n ≥ 3` (N-08): `x₃ = x₁²x₂`.
- **Necessity** (N-35): for `n = 2` and general weights `D⁻(W) > 1` is not necessary for sampling (`lowerDensity_not_necessary`).

A corrected version of the paper is [`fixed/hypersurfaces_fixed.pdf`](fixed/hypersurfaces_fixed.pdf). It follows the original proofs, so it still quotes the theorems of Berndtsson, Lindholm, Bishop and Beurling, and there Theorems 1 and 3
remain conditional for `1 ≤ p < 2`; the Lean proofs use none of this.

## Status

**No `sorry`, and no hypotheses from the literature.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The 28 theorems of [`comparator/statements.lean`](comparator/statements.lean) are accepted by
[comparator](https://github.com/leanprover/comparator) against the self-contained file [`FHChallenge.lean`](FHChallenge.lean) (see [`comparator/README.md`](comparator/README.md)). About 21,400 lines of Lean in 51 files; no linter warnings and `#lint` finds nothing ([`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md)).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (Levi forms, the smooth `∂̄`-Poincaré lemma, Montel, Jensen, prescribed zeros; for `Omitted/` also the area formula, the Newtonian kernel, Ascoli and the Schur test).

```sh
lake exe cache get
lake build FockHypersurfaces   # the Tau Ceti modules used are compiled on the first build
```

## Repository

| Path | Content |
|---|---|
| `FockHypersurfaces/` | the formalization, one file per module (`blueprint/README.md`, §3) |
| `FHChallenge.lean`, `FHSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design, one detailed proof document per module, quality pass |
| `reviews/` | independent reviews: scaffold (rv1–rv3), paper audit (rv4), corrected paper (rv5), the results of `Omitted/` (`rv_omitted_*`) |
| `NOTEBOOK.md` | errors, gaps, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by Claude Opus 5.6, implementation by Claude Sonnet 5.6. License: Apache-2.0.
