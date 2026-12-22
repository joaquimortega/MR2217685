# M19 Lines (Section 7, preliminaries)
Depends on: M18, `TauCeti…PrescribedZeros`.

1. **exists_entire_zeros**: `TauCeti.exists_holomorphic_with_zero_orders` on `Ω = univ` with multiplicity `1` on `Γ` (closed and discrete, being separated): order `1` means `σ γ = 0`, `σ'(γ) ≠ 0`; order `0` means `σ ≠ 0`.
2. **isDefining_coord**: `d(σ∘x₀) = σ'(x₀)dx₀`. **isUniformlyFlat_coord**: `ker = {v ; v₀ = 0}`, its orthogonal is `ℂe₀`. If `w₁+ν₁ = w₂+ν₂`, the coordinates `≠ 0` of `w₁, w₂` agree and `|w₁(0) - w₂(0)| ≤ ‖ν₁‖+‖ν₂‖ < δ`, so they agree.
3. **integral_…_one**: identify `Cn 1` with `ℂ` (isometry, measure preserving). Both sides are additive in `χ`; `Γ ∩ supp χ` is finite. Near the support `σ = ∏(z-γ_i)·g` with `g ≠ 0` (`Tau Ceti`/Mathlib factorisation of divisors), `∫log|g|levi χ = 0` (M02(3)), and `∫_ℂ log|z-γ| ¼Δχ = (π/2)χ(γ)`: the sibling MR1340337 (`Potential`, `Complex/Pompeiu`) has it; also
   `TauCeti…PDE/FundamentalSolution`. With `v = v₀e₀`, `levi χ x v = |v₀|²¼Δχ`.
4. **…_two**: Fubini in `x = (z,ζ)`; expand `levi χ x v = |v₀|²∂_z∂̄_zχ + |v₁|²∂_ζ∂̄_ζχ + 2Re(v₀v̄₁∂_z∂̄_ζχ)`. For fixed `z` the integrals over `ζ` of the last two terms vanish (derivatives in `ζ` of compactly supported functions), and `log|σ(z)|` does not depend on `ζ`. For the first use 3 for fixed `ζ` and Fubini.
5. **lintegral_area_one**: `μH[2·1-2] = μH[0]` gives mass `1` to points (`hausdorffMeasure_zero_singleton`), and `W` is countable: `lintegral_countable`.
6. **exists_lintegral_area_two**: `W = ⋃_{γ∈Γ}{γ}×ℂ`, a countable disjoint union of closed sets; `ζ ↦ (γ,ζ)` is an isometric embedding of `ℂ`, so `μH[2]` on the line is the image of `μH[2]` on `ℂ` (`Isometry.hausdorffMeasure_image`/`map`), which is `a·vol`, `0 < a < ∞`.
7. **restrict_line**: `φ` is `C²`, so `m‖v‖² ≤ levi φ ≤ M‖v‖²` pointwise (as M18(1)); `levi` of the restriction is `levi φ (γ,x₀) (0,v₀)`; then M01(7).
