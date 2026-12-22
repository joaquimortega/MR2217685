# Quality pass A: M01-M07 (Levi, LogNorm, WeaklyHolomorphic, BasicEstimate, Hormander, Hormander/*, Twisted, Gauge)

Criteria: filters Q1-Q6 as in `QUALITY_PASS.md`. Branch `impl/qa`, starting at `8fc3532`.

## Checks on the final tree
* `scripts/lbuild` (all modules) and `scripts/lcheck Interpolation` succeed. The only warnings in the full build are the `sorry`s of
  `Lines.lean` and `Sequences.lean`, which are outside this pass.
* `scripts/check_statements.py scaffold-reviewed .`: `OK: no statement changed`. `Defs.lean` unchanged.
* The 11 files contain no `sorry`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats`; no line exceeds 100 characters.
* `#print axioms` of `hormander`, `exists_localized_solution`, `exists_gauge`, `weighted_submean`,
  `integral_log_norm_mul_levi_nonneg`: `propext`, `Classical.choice`, `Quot.sound`.
* `linter.flexible`, run on scratch copies of the 11 files (with a positive control): no warning.
* `#lint` (14 linters): 2 findings, both `unusedArguments` (`[NormedSpace ℝ E]` in `memLp_two_wMeas_iff` and `norm_sq_toLp_wMeas`); the arguments were removed afterwards.
* `scripts/check_binders.py`: 2 binders flagged, one in this scope (`integral_delta_mul_conj_delta`, private; the sum is meant to be
  under the integral), one in `FlatMass`.
* Longest declaration: `basic_estimate`, 94 lines with docstring.

## Q1: library duplicates
Changed: local proofs of continuity of `∂_v f`, `∂̄_v f` are now Tau Ceti's `ContDiff.continuous_(conj)WirtingerDeriv_apply`;
commutation of Wirtinger derivatives is `wirtingerDeriv_conjWirtingerDeriv_comm` (replaces a private lemma in BasicEstimate) and
`conjWirtingerDeriv_conjWirtingerDeriv_comm` (in `isClosedForm_dbar`); `conjWirtingerDeriv_fun_mul`, `_fun_sub`, `wirtingerDeriv_add`,
`DifferentiableAt.conjWirtingerDeriv_eq_zero`, `conjWirtingerDeriv_of_notMem_tsupport`; the squared `L²` norm of a class is Tau Ceti's
`MemLp.norm_toLp_sq`; coordinate expansion through `EuclideanSpace.basisFun`.

Kept: `conjWirtingerDeriv_wirtingerDeriv_eq_leviForm` (copy of a Tau Ceti lemma whose module is not prebuilt);
`exists_inner_eq_of_bound` (copied from MR1655834; `exact?` finds only itself); `norm_sq_antilinear`, `ofReal_exp_mul_exp_neg`,
`sum_smul_single` (`exact?` finds only the project lemma).

Search: `exact?` on 12 statements (two heartbeat timeouts, which are not evidence of absence) and keyword `grep` in Mathlib and Tau Ceti.
Most lemmas in the scope were not searched one by one.

## Q2: project duplicates
One copy now, in the lowest module:
* WeaklyHolomorphic: `sum_smul_single`, `hasCompactSupport_wirtingerDeriv_apply`, `hasCompactSupport_conjWirtingerDeriv_apply`,
  `differentiable_sub_of_conjWirtingerDeriv_eq` (Twisted twice, Gauge), `IsClosedForm.contDiff_apply`;
* Levi: `levi_eq_zero_of_notMem_tsupport` (made public), `hasCompactSupport_levi_apply`;
* Hormander/Weighted: `ofReal_exp_mul_exp_neg`, `memLp_two_mul_exp_neg_half` (was private in Twisted);
* private in one file: `integrable_mul_conjWirtingerDeriv` (Hormander).

Not changed, because the files are outside this scope:
* `hasCompactSupport_levi` (Kernel) and `levi_test_eq_zero` (FlatMass) duplicate the two Levi lemmas above;
* `integrable_mul_levi` (Kernel) and `integrable_mul_levi_test` (FlatMass) have the same hypotheses; so do `IsTest.comp_sub` (Kernel)
  and `isTest_comp_sub` (FlatMass), and `IsDefining.exists_ne_zero` (RegularPair) and `exists_ne_zero_of_isDefining` (FlatMass).

This comparison was by signature text and keywords, so differently stated duplicates may remain.

## Q3: hypotheses, instances, imports
* Removed imports: `CauchyIntegralPolydisc` in Hormander, Twisted, Gauge (it arrives through Levi). `Wirtinger.WholeSpace` moved from
  WeaklyHolomorphic to Hormander, its only user.
* Added imports: `Lp.Norm` (Tau Ceti) in Weighted and Duality; Weighted in Twisted.
* The original imports were removed one at a time and the file recompiled; all the others are needed for the file to compile.
  Whether a `public import` could be a plain `import` was not tested.
* Kept: the hypothesis `hα` of `dbarAdj_smul`, which the proof uses but which is mathematically unnecessary; all its uses are for test forms.
* Whether other hypotheses could be weakened was not tested.

## Q4: proofs
* Over 100 lines before: `weak_estimate`, split into `tendsto_integral_cutoff_sq`, `…_adjoint`, `…_curl`;
  `estimate_of_compactSupport`, with `exists_radius` taken out.
* Proofs between 70 and 100 lines (`basic_estimate`, `estimate_of_compactSupport`, `ae_ne_zero_and_integrableOn`,
  `localized_estimate`, `sqrt_weight`, `exists_weak_solution`, `norm_dbar_primitive_le`, and others) were kept: each is one argument.

## Q5: names and docstrings
Every public `theorem`, `def`, `structure` and `instance` in scope has a docstring. No public declaration was renamed. Some private
lemmas have none. The accuracy of existing docstrings was checked by reading, not mechanically.

Proposed renames (not done: other branches use the names):

| Now | Proposed |
|---|---|
| `le_circle_integral` | `le_circle_average_of_levi_nonneg` |
| `weighted_submean` | `rpow_norm_mul_exp_neg_mul_integral_le` |
| `weighted_le_of_circle` | `norm_mul_exp_neg_le_of_circle` |
| `volume_zeroSet` | `volume_zeroSet_eq_zero` |
| `norm_sq_antilinear` | `norm_sq_eq_sum_norm_sq_apply_single` |
| `contDiff_antilinear` | `contDiff_of_forall_apply` |
| `eq_sum_innerSLFlip` | `eq_sum_apply_single_smul_innerSLFlip` |
| `isClosedForm_dbar` | `isClosedForm_conjWirtingerDeriv` |
| `weak_estimate` | `mul_integral_norm_sq_le_of_weakly_closed` |

## Q6: blueprint
M01-M07 have implementation notes describing the final proofs. The plans above the notes are the original ones.

Not run: `lake comparator`.
