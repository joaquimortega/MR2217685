# Final quality pass

Filters, after the review criteria of Tau Ceti: **Q1** no lemma that Mathlib or Tau Ceti already have; **Q2** no duplicates inside the
project; **Q3** no unused hypotheses, instances or imports; **Q4** no overlong or fragile proofs (no non-terminal `simp`); **Q5** names in
Mathlib style and docstrings for public declarations; **Q6** the blueprint describes the final proofs. Linter warnings are corrected,
never suppressed.

| Part | Modules | Report |
|---|---|---|
| A | M01–M07: Levi, LogNorm, WeaklyHolomorphic, BasicEstimate, Hormander, Twisted, Gauge | `QUALITY_PASS_A.md` |
| B | M08–M18: Flat to Sampling | `QUALITY_PASS_B.md` |
| C | M19, M20: Lines, Sequences | below |

## Part C
* `exists_isDominating_lines` (106 lines) and `theorem3` split (`exists_larger_radius`, `isHolomorphicOn_lines`); docstrings added to 15 public lemmas.
* `isUniformlyFlat_coord`: the hypothesis `∀ z ∈ Γ, deriv σ z ≠ 0` was not needed and was removed. This is the **only statement of the
  reviewed scaffold that changed**, and `scripts/check_statements.py` reports it. No main theorem is affected.
* Q1 and Q2 were not searched systematically in these two modules.

## Checks on the whole project
* `lake build`: no warnings. No `sorry`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats`; no line over 100 characters; no
  declaration over 100 lines; no file over 1500 lines.
* `#lint` (14 linters): 0 errors in 615 declarations.
* `linter.flexible`: no warnings.
* `scripts/check_binders.py` (sums and integrals that may extend further than intended): 2 flagged, both as intended.

## Known limits
The search for library duplicates was by keyword and, in part A only, by `exact?` on 12 statements. Whether hypotheses of auxiliary
lemmas can be weakened was not tested. The renames proposed in parts A and B were not done: the statements, with their names, had been frozen after review.

## The results of `Omitted/` (M21)
* Build without warnings; no `sorry`, `axiom`, `native_decide`, `set_option`, `nolint`; `#lint`: 0 errors in 1,067 declarations of the library.
* No public statement of the other files changed. Four theorems are new there (`exists_gauge_ball`, `exists_canonical_localized_solution`, `canonical_solution_unique`, `integrable_mul_conj`) and six private lemmas are public (`sq_weighted_mul_integral_le`, `fockNorm_top_lt_top`, `integrable_sq_sub`,
  `tsum_sections_le`, `ofReal_tsum_integral_le`, `finrank_real_Cn`).
