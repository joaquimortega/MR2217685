# rv1 — Defs and M01–M07 (Levi, LogNorm, WeaklyHolomorphic, BasicEstimate, Hormander, Twisted, Gauge)

Referee report, 2026-12-22. Tests in `scratch/rv1/` (`t1`–`t3.lean`, `mkh.py`). "Checked in Lean" means a proof compiled there;
"by hand" means I redid the computation on paper; everything else is stated as such.

## Verdicts
| Module | Statements | Written proof |
|---|---|---|
| M00 Defs | accept | – (minor 1, 2) |
| M01 Levi | accept | accept (minor 3) |
| M02 LogNorm | accept | accept |
| M03 WeaklyHolomorphic | accept | accept; two shared lemmas missing (minor 4) |
| M04 BasicEstimate | accept | accept (minor 5) |
| M05 Hormander | accept | accept, one step too terse (minor 6, 7) |
| M06 Twisted | accept | accept (minor 4) |
| M07 Gauge | accept | accept (minor 4, 8) |

No blocker and no major in these modules. One **major** found outside my part, in M11 (finding 0).

## Findings
**0. `IsWeight.abs_avg_sub_le` (Kernel.lean, M11) — major, false as stated.** For `n = 0` every `v` is `0`, so `IsWeight m M φ` holds for
every real `M`, also `M < 0`. Then the left side is `0` and the right side `M r₂² ∫k < 0`. Checked in Lean (`t2.lean`, `kernel_bug`: the statement
implies `False`; it uses the scaffold's `exists_isCutoff` and `integral_pos`, still `sorry`, both true for `n = 0`).
Fix: add the hypothesis `(hM : 0 ≤ M)`. The users are not affected: M13 treats `n = 0` separately, and `n ≥ 1` gives `m ≤ M`.
The other statements with `M` in my modules were tested for the same defect and are fine (`weighted_submean` has `hM`; in `weighted_le_of_circle`
and `exists_gauge` a negative `M` is harmless).

**1. `IsWeight`, docstring — minor.** "Continuous after a change on a null set": a plurisubharmonic function with these bounds is itself continuous
(it is determined at every point by its averages). Say so; then `continuous` is visibly no loss with respect to p. 79.

**2. `count` — minor.** `ncard` of an infinite set is `0`. Harmless in Theorems 3 and 4, where `Γ` and `Λ_γ` are separated; mention it in the docstring.

**3. `le_circle_integral`, blueprint item 8 — minor.** The Poisson modules of Tau Ceti (`Complex/Poisson/*`) are not built in the shared package
directory, and `subharmonicOn_of_laplacian_nonneg` gives means over discs, not over circles. A proof without the Poisson integral: let
`W(t) = (2π)⁻¹∫ w(e^{iθ}t) dθ`; it is `C²` near the closed disc, radial, `ΔW ≥ 0`. `W + ε|t|²` has a positive Laplacian, so no interior local maximum,
so `W(0) ≤ W(1) + ε`. Let `ε → 0`.

**4. Shared lemmas missing from M03 — minor, but three modules need them.** The interfaces want an operator-valued `g : Cn n → (Cn n →L⋆[ℂ] ℂ)` smooth and closed.
M06 (`G = ∂̄U`), M07 (`β = ∂̄(φ - m)`) and M15 must all produce one, and M05, M06 need the norm. Tau Ceti's `complexAntilinearPartL` has values in
`E →L[ℝ] F`, not in `→L⋆`, so it does not give the smoothness. Add to M03 (proofs compiled in `t2.lean`, `t3.lean`, ready to copy):
* `contDiff_antilinear : (∀ v, ContDiff ℝ ∞ fun z ↦ g z v) → ContDiff ℝ ∞ g`;
* `isClosedForm_dbar : ContDiff ℝ ∞ u → IsClosedForm (conjWirtingerDeriv u)`;
* `norm_sq_antilinear : ‖g‖ ^ 2 = ∑ j, ‖g (EuclideanSpace.single j 1)‖ ^ 2`.

**5. Imports — minor.** `differentiableAt_iff_conjWirtingerDeriv_eq_zero` (M03) is in `Wirtinger/Holomorphic`, which `WholeSpace` imports privately: import it explicitly.
The identity `∂̄ₖ∂ⱼφ = leviForm φ z eₖ eⱼ` (M04, items 2 and 5) is `conjWirtingerDeriv_wirtingerDeriv_eq_leviForm` in `Wirtinger/LeviForm`, which is **not built** (its three
Tau Ceti imports are). Add `public import TauCeti.Analysis.Complex.Wirtinger.LeviForm` to `BasicEstimate.lean` now and build once, before the implementers start;
`scripts/lcheckfile` cannot do it, and implementers may not touch the packages.

**6. M05, step 2 — minor.** "`δβ = b` weakly" is stated with the weight, but the mollification uses the unweighted equation. Add: apply the hypothesis to `w e^{φ}` (again a complex test
function) and conjugate; this gives `-∑∂ⱼβⱼ + ∑φⱼβⱼ = b` in the sense of distributions. Test functions here are complex-valued, `IsTest` is real.

**7. M05, library — minor.** `ρ_ε ⋆ f → f` in `L²` is `tendsto_eLpNorm_normed_convolution_sub` (Tau Ceti, `MeasureTheory/Function/Lp/ApproximateIdentity/Basic`, built). M05 is by far the
longest proof of the seven; split it (weighted space and `N`; the claim; duality; regularity).

**8. M07 — minor.** `m(z) = ∫₀¹ ∂̄φ(tz)(z) dt` is the same function without coordinates, probably easier for the differentiation under the integral. For `M < 0` replace `M` by `max M 0`
(also right for `n = 0`).

## What was checked
**Normalisations.** `conjWirtingerDeriv = ½(D + i D(i·))`, `wirtingerDeriv = ½(D - i D(i·))`. `leviForm` is antilinear in the *first* variable:
`leviForm f x eₖ eⱼ = ∂²f/∂zⱼ∂z̄ₖ`. `levi = (leviForm v v).re` holds by `rfl` after `re_leviForm_apply`, and the two real structures on `Cn n` agree with reducible transparency (Lean).
`leviMatrix φ i j = ∂²φ/∂zᵢ∂z̄ⱼ` (by hand).

**M04.** Every sign and the factor `½` redone by hand. Also exactly, by computer algebra (`mkh.py`, `n = 2`, non-diagonal complex Hermitian quadratic `φ`, two random polynomial forms, Gaussian moments):
`∫|δα|² + ½∑ᵢⱼ∫|∂̄ᵢαⱼ - ∂̄ⱼαᵢ|² = ∑∫|∂̄ₖαⱼ|² + ∫∑φ_{jk̄}αⱼᾱₖ` with defect `0`; with the transposed Levi matrix it fails, so the index order in item 5 matters and is right.
`integral_dbarAdj`: defect `0`. (Polynomial forms are not compactly supported; the identity is the same.)

**M05.** `N` is closed and contains `g` and every `∂̄w`; the projection step is right (`α₂ ⊥ ∂̄w`, so `δα₁ = δα` weakly, and `α₁ ∈ N`); the commutator needs no Friedrichs lemma since `φⱼ` is only a
zero-order term and the supports stay in a fixed compact set; the error is `≤ (C/R²)‖β‖²`; constant `c⁻¹` for this `levi`. Step 5: `δ(e^φχ̄eⱼ) = -e^φ ∂ⱼχ̄`, correct.

**Operator norm.** It equals the Euclidean norm of the coefficients (Lean), so `c⁻¹` in `hormander` and `‖∂̄q‖ ≤ ½` in M06 are right.

**M06.** `levi q = ½q⁻¹‖v‖² - ¼q⁻³|⟨v, z-z₀⟩|² ∈ [0, ½‖v‖²]`; `levi ψ ≥ c/2`; `κ²/c ≤ ¼`; `C = 16/(3c)`. The term absorbed is finite because `η ≥ 0`. `U ⊥ U - V` is right.
`κ`, `C` depend only on `c`.

**M07.** `∂̄m = ∂̄φ - β`, `∂m = conj β`, `φ = Re(G₁ + G₂) + 2 Re a`: correct, with `Re H` pluriharmonic, so `|levi q| ≤ M‖v‖²`.

**M01, M02.** All constants redone. `hz : F z ≠ 0` in `log_norm_mul_integral_le` is necessary (`log 0 = 0`). `u` outside `U` is never used, since the test function or kernel vanishes there.

**`n = 0`.** All statements of my modules are true (by hand). For the main theorems the zero set is empty, `D⁺ = D⁻ = 0`.

**Defs against the paper.** Weight (p. 79), `T` with `dT ≠ 0` (p. 80), `Υ_W` and `D±` (pp. 80–81), norms, interpolation and sampling (p. 80), sequences (pp. 102–104): faithful.
`leviMass` is the mass of the open ball for both currents, the factor `1/Vol` cancels, and for `v ≠ 0`, `r > 0` the denominator is in `(0,∞)`. Check of the scale: `n = 1`, `φ = |z|²` gives
`D = #/(2r²)`, critical value `1`, as in the Fock space. `IsUniformlyFlat` is implied by (F), so the theorems are not weaker than printed. Area for `n = 1` is counting measure.
`p` ranges over `(0,∞]`.

**Interfaces.** `exists_gauge` → M14 (ball of radius 1, `|levi φ| ≤ M`), `exists_localized_solution` → M16 (weight `2Φ + 2e‖z‖²`, bound `2c`, constants independent of `e`), `weighted_le_of_circle` → M15,
`weighted_submean` → M16 agree. M16 for `n = 0` must pass `max M 0` to `weighted_submean`.

## NOTEBOOK candidates (against the PDF)
* p. 95, "`h` is identically zero on a neighborhood of `W`", and p. 95–96, "`h` is supported away from the singularity of `ξ`": wrong, as recorded in STATE: near `W`, `h = ∑ Gᵢⱼ ∂̄φⱼ`, and `Gᵢⱼ` vanishes only on `W`.
* p. 95, Berndtsson's theorem is applied to `ξ = φ + s_r`, which is singular, while the constants are said to depend on two-sided bounds: confirmed.
* p. 83, (2) and the proof of 3.1 (new): the normal direction is the *conjugate* of the coefficient vector of `dT`; `z + t·dT(z)` needs `conj(dT(z))`. Lean uses `kerᗮ`, which is right.
* p. 104, proof of Theorem 3 (new): `|a_{jk}|^p e^{pφ}` should be `e^{-pφ}` (twice, lines before and in the display with `g_j`). Misprint.
