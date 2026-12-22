# Quality pass B: M08-M18 (Flat, Division, Area, Kernel, Norms, FlatMass, RegularPair, LocalExtension, Patching, Patching/Cover, Interpolation, MaximumPrinciple, Sampling)

Criteria: filters Q1-Q6 as in `QUALITY_PASS.md`. Branch `impl/qb`, starting at `8fc3532`, with `impl/qa` merged
(pass A). `Lines.lean` and `Sequences.lean` are outside this pass.

## Checks on the final tree
* `scripts/lcheck Lines Sequences` (which builds `Sampling`) succeeds.
* `scripts/check_statements.py scaffold-reviewed .`: `OK: no statement changed`. `Defs.lean` unchanged.
* The 13 files contain no `sorry`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats`; no line exceeds 100 characters.
* `#print axioms` of `theorem1`, `theorem2`, `exists_extension`, `exists_sampling_constant`, `eq_zero_of_integrableOn`,
  `exists_patching`: `propext`, `Classical.choice`, `Quot.sound`.
* `linter.flexible`, on scratch copies of the 13 files (again on the files changed after the merge): no warning.
* `#lint` on the whole project: 0 errors in 527 declarations.
* `scripts/check_binders.py`: 2 binders flagged. The one in scope, `lintegral_log_graph_le` (FlatMass), is as intended: the `≤` is
  outside the integral (inside it the statement would not type-check).
* Longest declaration: `exists_approx_extension`, about 93 lines with docstring. No file is over 800 lines.

## Q1: library duplicates
Changed: `integrable_exp_neg_mul_norm` is now Tau Ceti's lemma of the same name (kept as a one-line wrapper);
`not_integrableOn_norm_sub_rpow` uses `TauCeti.integrableOn_norm_rpow_ball_iff`; smoothness of entire functions uses
`Differentiable.contDiff_of_finiteDimensional`; `sum_eq_sum_of_forall_ne_zero` uses `Finset.sum_congr_of_eq_on_inter`; holomorphy of
`F₀ - T u` uses the project lemma `differentiable_sub_of_conjWirtingerDeriv_eq` instead of two private lemmas.

The search was by `grep` in Mathlib and Tau Ceti for likely names and statements. `exact?` was not run systematically, and most
lemmas in the scope were not searched one by one.

## Q2: project duplicates
One copy now, in the lowest module that needs it:
* Flat: closedness of `W`, continuity of holomorphic functions on `W`, differentiability of their composition with a map into `W`,
  the chart coordinates (`coordsCLM`, `measurePreserving_coords`, derivative);
* Kernel: operations on test functions, cut-off bounds, volumes of balls, `levi_sub`, the Levi form of `u + a‖x - x₀‖²`, Levi bounds
  of averages;
* Norms: the suprema for `p = ∞`; FlatMass: `IsDefining.exists_ne_zero`, `ae_ne_zero`; Area: local finiteness of the area measure;
  Interpolation: integrability of exponential and Gaussian kernels;
* from Levi (pass A): `levi_eq_zero_of_notMem_tsupport`, `hasCompactSupport_levi_apply`.

Removed public declaration, not in the scaffold: `FH.isClosed_zeroSet` (Flat). Use `IsDefining.isClosed_zeroSet`.

Left: `integrable_sq_mul_gaussian` (Gauge) proves its own Gaussian integrability, below `integrable_exp_neg_mul_norm_sq` in the
import order. The comparison was by signature text and keywords, so differently stated duplicates may remain.

## Q3: hypotheses, instances, imports
* Removed an unused hypothesis in the new private lemma `exists_normal_circle`; `#lint` finds no unused arguments.
* Each import line was removed in turn and the file recompiled. Some can be removed only because they arrive through another import
  (`CauchyIntegralPolydisc` in Area, Norms, FlatMass, MaximumPrinciple; `WeaklyHolomorphic`, `Division` in Patching; `Norms` in
  Interpolation; `Area`, `Norms` in Sampling). They were kept, as naming what the file uses. Part of this run overlapped with the
  merge of pass A and was not repeated. `public import` versus `import` was not tested.
* Whether hypotheses of public statements could be weakened was not tested.

## Q4: proofs
Split, among others: `exists_isDominating` and the approximate extension (both over 100 lines before), `norm_le_of_isDominating`,
`fockNorm_top_le`, `singularity_bounds`, `PatchData.norm_le_of_near`, `setIntegral_sub_mul_le`, `isDominating_add_norm_sq`.
The remaining proofs of 60 to 95 lines were kept: each is one argument.

## Q5: names and docstrings
Every public declaration in scope has a docstring; their accuracy was checked by reading only. Private lemmas do not all have one.

Proposed renames (not done: the names are in the scaffold or may be used by `Lines`, `Sequences`):

| Now | Proposed |
|---|---|
| `trace_submean` | `ofReal_rpow_le_lintegral_area_ball` |
| `singularity_bounds` | `avg_log_norm_bounds` |
| `abs_inv_mul_sub_le` | `abs_inv_mul_sub_le_of_abs_sub_mul_le` |
| `norm_le_of_far` | `PatchData.norm_le_of_far` |
| `sum_eq_sum_of_forall_ne_zero` | `Finset.sum_eq_sum_of_forall_ne_zero` |
| `integrable_exp_neg_mul_norm` | remove (Tau Ceti's lemma) |

## Q6: blueprint
M08-M18 and M10b have implementation notes describing the final proofs. The plans above the notes are the original ones.

Not run: `lake comparator`.
