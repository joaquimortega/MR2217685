# Final review of the results in `Omitted/` (M21)

Independent review, after the proofs. Print compared: pp. 79–82, 87–89, 97–105, as extracted text; pp. 88, 98, 103, 104 also as page images. Severity: **blocker**, **major**, **minor**.
State reviewed: the last commit of the branch with the uncommitted move of the definitions of `Omitted/Defs.lean` to the end of `Defs.lean`.

**Verdict: accept after changes.** No blocker. No statement is false, vacuous or true through a junk value. Majors: F-1 (two hypotheses hidden from the linter), F-2 (the comparator run is still missing).

## What was checked
* **Statements.** The 14 new ones agree with the print as corrected in N-01, 20, 22, 23, 36. Constants recomputed: `π c(N)(N-1)!2^{N-1} = (N-2)!/(2π^{N-1})`, that is `n!/(2π^{n+1})` for `N = n+2`; `π/2` in `lelongPoincare` is right for `n = 0` too (counting measure).
  Junk values are harmless: `log 0` on a null set (`T ≢ 0` by `IsDefining`), `0^{2-2n} = 0` at `ζ = z` excluded, `r ≤ 0` in `prop41_levi` gives averages `0` and `lelongPoincare`, empty `V`, `W`, `Γ_j`, dimension 0.
* **`lowerDensity_not_necessary`** proves the claim: `density` is the quotient of p. 81 (mass of the open ball for both currents, supremum over `v ≠ 0`), `lowerDensity` the `liminf` of the infimum, `IsSampling` is (1) with a constant that may depend on `p`; `φ` is a weight in the sense of p. 79, `W` is flat.
  The proof bounds the density by `1 - η/4` on the balls `B((a_k,0),R_k)`, `R_k → ∞`. Nothing is hidden. The scope (sampling, `n = 2`, general weights, not the one-scale condition) is stated in N-35.
* **Old files.** No public statement changed (`exists_gauge`, `exists_localized_solution` are word for word the same, now deduced from stronger ones). `Defs.lean`: the old text is unchanged, the added definitions are word for word those of `Omitted/Defs.lean`.
* **Code.** No `sorry`, `axiom`, `native_decide`, `set_option`, `nolint`; no line over 100 characters, no declaration over 100 lines. `#print axioms` of the 14 theorems, run on the current build: `propext`, `Classical.choice`, `Quot.sound`. No unused lemma was found by a search by name.
* **Generators.** Run in a copy: `statements.lean`, `config.json`, `FHChallenge.lean` are reproduced; 28 theorems; the files named in `formalization.yaml` are right.
* **Not checked:** the number of declarations of `#lint` (1,075); the proofs that Lean checks (helper proofs were not read); duplicates with Mathlib and TauCeti beyond a short search by name (Schur's test, limits of derivatives, Riemann sums, coordinates).

## Lean
* **F-1, major. Hypotheses that are not used, hidden from the linter with `have _ := h`** (forbidden by `blueprint/GUIDE_impl.md`; it makes "Linter warnings are corrected, never suppressed" in `QUALITY_PASS.md` false).
  * `InterpolationConstant.lean`, `exists_interpolation_constant`: delete `hA`, the line `have _ := hA`, `δ` in the `variable` line, and "uniformly separated and" in the docstring; in `ProductInterpolation.lean`, `exists_step`: delete the two arguments `(isSeparatedSet_lineSet …)`.
    Then `isSeparatedSet_lineSet` has no use (delete it), and `hΓ₂` is not used in `exists_step` nor in `claim_interpolating`: delete it in both.
  * `ProductSampling.lean`, `claim_sampling`: delete `hΓ₂` and the line `have _ := hΓ₂`.
  * Docstrings of the two claims: "`Γ₁` uniformly separated, `Γ₂` arbitrary" (the paper assumes separation at the beginning of Section 7). Both theorems become stronger. In `M21_Omitted.md`, part D, "`Γ₁, Γ₂ ⊂ ℂ` separated" → "`Γ₁` separated". Regenerate `statements.lean`, `FHChallenge.lean`.
* **F-2, major (open step).** `README.md` says that the 28 theorems are accepted by comparator; `last_run.log` ends with "Const does not match … `FH.newtonDifference`". Repeat the run after the last change of a statement, and commit only a log that ends with "Your solution is okay!".
* **F-3, minor. Duplicates.**
  * `LelongPoincare.lean` `exists_ne_zero` = `IsDefining.exists_ne_zero` (`FlatMass.lean`): use it and delete the copy.
  * `Example.lean` and `ExampleWeight.lean`: `dist_coord_le` twice; it is `PiLp.dist_apply_le x y 0` of Mathlib. Delete both.
  * `Example.lean` `le_exampleRadius` = `ExampleWeight.lean` `le_radius`: keep one, public.
  * `ProductInterpolation.lean` `differentiable_tensor'` = `ProductSampling.lean` `differentiable_tensor`, same proof: move one to `ProductNorms.lean`.
  * `InterpolationConstant.lean` `exists_weighted_le_fockNorm` (all `n`) and `ProductNorms.lean` `exists_weightedAbs_le_fockNorm` (`n = 1`), same proof: put the first one, public, in `Discretize.lean` and deduce the second.
  * `Discretize.lean` `tsum_indicator_ball_le` (radius 1) and the second half of `Reproducing.lean` `tsum_setLIntegral_le` (radius `R`): state the first for radius `R`, public, and use it.
  * `GraphArea.lean` `finrank_real_Cn` = the private lemma of `Area.lean`; `volume_ball_cn_one` repeats the end of `volume_ball_eq` (`Sequences/Lattice.lean`): make the old ones public, or leave them.
  * `ProductInterpolation.lean` `lintegral_rpow_kernel_le` is Schur's test, `TauCeti.lintegral_rpow_lintegral_mul_le` (`TauCeti/MeasureTheory/Integral/SchurTest.lean`, prebuilt): use that one if its form fits (not tried).
* **F-4, minor. Made public without need**: `zeroSet_eq_empty_of_dim_zero` (`Area.lean`) and `ofReal_le_lintegral_gaussian` (`Sampling.lean`) are used in no other file. Make them private again. `M21_Omitted.md`, A2, step 3, cites the first one, which `Omitted/` does not use: delete the citation.
* **F-5, minor.** `Newton.lean` has two module docstrings with the same title: delete the first.
* **F-6, minor.** Superfluous imports: `ProductInterpolation.lean` (`Defs`, `Twisted`, `Gauge`, `Lines`), `ProductSampling.lean`, `ProductNorms.lean`, `Example.lean`, `LelongPoincare.lean`, `WeightGauge.lean` (`Defs`): remove those that come with another import.

* **F-16, minor. Docstring of `IsWeakLimit`** (`Defs.lean`): "if `W` is, then `V` is, by `lemma63`" is more than `lemma63` says; it gives some flat limit of a subsequence. Write "by `lemma63` and the uniqueness of the zero set of a weak limit (not formalized)", and regenerate the challenge.

## Documentation
* **F-7, minor. Number of files.** Without `Omitted/Defs.lean` there are 51 files (52 with the root file; the 31 on `main` did not count it). Correct "52 files" in `README.md` and `formalization.yaml` (scope). "About 21,500 lines" is right.
* **F-8, minor. `QUALITY_PASS.md`, last line.** Four new theorems (`integrable_mul_conj` is missing), and seven private lemmas made public, not eight; five after F-4.
* **F-9, minor. `NOTEBOOK.md` N-09**: "The formalisation does not use `G`" is no longer true. Write: "The proofs of Theorems 1–4 do not use `G`; `prop41` treats `n ≥ 2`." Table, N-10: "– (not used)" → "`prop41` (the result; other proof)".
* **F-10, minor. N-36.** The kind **E** is too strong. Pages 103–104 say only "where `Γ₁`, `Γ₂` are sequences in `ℂ`": the empty sequence is not excluded, so read literally the Claim fails for it. But this is a degenerate case, and for sequences that are not empty the Claim is true (`claim_interpolating`). (That `Γ₁×∅` is interpolating was checked in Lean.)
  Kind → **C, S**, also in the table. First sentence → "The Claim for interpolation needs both sequences not empty, which the paper does not say: `Γ₁×∅` is empty, so interpolating, for every `Γ₁`."
  "Its proof in the paper uses" → "The paper deduces it from the characterization in one variable, which uses". Add: "The paper assumes separation (beginning of Section 7); Lean needs it for `Γ₁` only" (after F-1).
* **F-11, minor. Lemma 6.7 is proved for uniformly flat `V` only.** The docstring says so; `README.md` (row of Lemmas 6.3–6.10) and `NOTEBOOK.md` (table, N-23) do not. Add "(6.7 for uniformly flat `V`)".
  In N-23 the lemma is proved for every `V`: add "In Lean: `lemma67`, for uniformly flat `V`, from `theorem2`."
* **F-12, minor. `README.md`, "Not formalized".** The old text listed "the expression of `Υ_W` as an average of areas". `lelongPoincare` gives it for test functions, but no theorem states `leviMass (log|T|) z r v = (π/2)∫_{W∩B(z,r)}|⟨v,ν⟩|²dA`. State it, or add: "the formula for `Υ_W(z,r)` itself, which follows from `lelongPoincare`".
  Row of Section 4: add "`n ≥ 2`" to formula (3). `blueprint/README.md`, §1, has "Not formalised: the remark on p. 105" only: refer to the list of `README.md`.
* **F-13, minor. N-20, table.** `IsWeakLimit` is a definition, and the counterexample to the printed definition is not formalized: write "`IsWeakLimit`, `lemma65` (corrected)". N-33: add that Lemmas 6.3–6.9 are proved in Lean separately.
* **F-14, minor. `blueprint/M21_Omitted.md` is still a plan.** Delete the paragraph "Order: … Cap of each part …" and the column of estimates (real sizes: A 1478, B 479, C 429, D 3354, E 1248, N 1608 lines).
  The column of files lacks `FlatCondition`, `LogConvergence` (A), `InterpolationConstant`, `CanonicalProjection`, `CircleSum`, `Reproducing` (D), `GraphArea` (N).
  D3, step 1: Lean does the Baire step and the iteration by hand (`traceBall`), not with the open mapping theorem of the library. D3, step 2: describe the net of Lean (1/4-separated) from the start, not `ℤ[i]` "then replace".
  N3: `integral_laplacian_mul_newtonianKernel_sub` and `setAverage_ball_newtonianKernel_sub_lt` are not used; Lean uses `setIntegral_ball_newtonianKernel_sub_lt` and `contDiff_newtonianKernel_convolution`.
  The mathematics of all parts agrees with the Lean proofs where compared (statements of the steps, order of the constants, statements and main proof of part E).
* **F-15, minor. `blueprint/M07_Gauge.md`, `M06_Twisted.md`** do not mention the new `exists_gauge_ball` (one `H` for all balls) and the orthogonality in `exists_canonical_localized_solution`: one line each.
* **F-17, minor. `formalization.yaml`, description**: "the condition of Theorem 2 is not necessary for sampling" has no scope. Add "for `n = 2` and general weights", as in `README.md`.

No local paths or private data were found in the changed files.
