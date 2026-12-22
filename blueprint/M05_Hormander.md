# M05 Hormander — existence with `L²` estimates
Depends on: M04, M03. Paper: quoted (p. 95, [Hor-90]). Write `⟨·,·⟩` for the inner products of `H = L²(e^{-φ})` and `Hⁿ = L²(e^{-φ}; ℂⁿ)`; `g = (gⱼ)`, `gⱼ = g(·)(eⱼ)`; `‖g z‖² = ∑|gⱼ|²` (norm of an antilinear
functional on `ℂⁿ`; prove by Riesz or Cauchy–Schwarz in both directions). Practical choice: work in the unweighted `L²(volume)` with functions `f e^{-φ/2}`, or with `volume.withDensity`.

1. Let `N ⊂ Hⁿ` be the closed subspace of the forms `β` with `∫ (βⱼ ∂̄ₖχ - βₖ ∂̄ⱼχ) = 0` for all test `χ` and all `j, k` (weakly closed forms); closed because convergence in `Hⁿ` implies convergence in `L¹_loc` (`e^{φ}` is bounded on compact sets). `g ∈ N` by M03(1),
   and `(∂̄ⱼw)ⱼ ∈ N` for every test function `w`.
2. **Claim**: if `β ∈ N`, `b ∈ H` and `∑ⱼ∫ ∂̄ⱼw β̄ⱼ e^{-φ} = ∫ w b̄ e^{-φ}` for all test `w` (that is `δβ = b` weakly), then `c‖β‖² ≤ ‖b‖²`.
   Let `χ_R(z) = χ(z/R)`, `0 ≤ χ ≤ 1`, `χ = 1` on `B(0,1)`, support in `B(0,2)`, so `|dχ_R| ≤ C/R`. `β' = χ_Rβ` has compact support and, weakly, `δβ' = χ_R b - ∑(∂ⱼχ_R)βⱼ` and `∂̄ₖβ'ⱼ - ∂̄ⱼβ'ₖ = (∂̄ₖχ_R)βⱼ - (∂̄ⱼχ_R)βₖ`, both in `L²` with compact support.
   Mollify: `β'_ε = ρ_ε ⋆ β'`, test forms with support in a fixed compact set. The derivatives have constant coefficients, so `∂̄ₖβ'_{ε,j} - ∂̄ⱼβ'_{ε,k} = ρ_ε ⋆ (…)`, which converges in `L²`; and `δβ'_ε = -∑∂ⱼβ'_{ε,j} + ∑φⱼβ'_{ε,j} = ρ_ε ⋆ (δβ') + ∑(φⱼ(ρ_ε⋆β'ⱼ) - ρ_ε⋆(φⱼβ'ⱼ))`.
   Both `φⱼ(ρ_ε⋆β'ⱼ)` and `ρ_ε⋆(φⱼβ'ⱼ)` converge to `φⱼβ'ⱼ` in `L²`, so the commutator tends to `0` (no Friedrichs lemma is needed). Apply `basic_estimate` to `β'_ε` and let `ε → 0`:
   `c‖χ_Rβ‖² ≤ ‖χ_R b - ∑(∂ⱼχ_R)βⱼ‖² + (C/R²)‖β‖²`. Let `R → ∞`.
3. For a test form `α` write `α = α₁ + α₂`, `α₁ ∈ N`, `α₂ ⊥ N`. For test `w`, `⟨∂̄w, α₂⟩ = 0`, so `⟨∂̄w, α₁⟩ = ⟨∂̄w, α⟩ = ⟨w, δα⟩` (`integral_dbarAdj`), that is `δα₁ = δα` weakly. By 2, `c‖α₁‖² ≤ ‖δα‖²`. Since `g ∈ N`, `|⟨g, α⟩|² = |⟨g, α₁⟩|² ≤ ‖g‖²‖α₁‖² ≤ c⁻¹‖g‖²‖δα‖²`.
4. So `δα ↦ ⟨α, g⟩` is well defined and bounded by `c^{-1/2}‖g‖` on the subspace `{δα}` of `H`; extend it by Hahn–Banach (or to the closure and by `0`) and use Riesz: there is `v ∈ H`, `‖v‖² ≤ c⁻¹‖g‖²`, with `⟨v, δα⟩ = ⟨g, α⟩` for all test forms `α`.
5. By `exists_contDiff_conjWirtingerDeriv_eq` there is a smooth `u₀` with `∂̄u₀ = g`. For all test forms, `⟨u₀, δα⟩ = ⟨g, α⟩` (`integral_dbarAdj`). With `α = e^{φ}χ̄ eⱼ`-type forms (any test form is `e^{φ}` times a test form) this says `∫ (v - u₀) ∂̄ⱼχ = 0` for all test `χ`; so
   `v - u₀ = h` a.e. with `h` entire (M03(2)). `u = u₀ + h` is smooth, `∂̄u = g`, `u = v` a.e.
Notes. (i) In 2 the weak equation is given with the weight; apply it to `w e^{φ}` (again a complex test function) and conjugate: `-∑∂ⱼβⱼ + ∑φⱼβⱼ = b` in the sense of distributions. This unweighted form is what is mollified.
(ii) `ρ_ε ⋆ f → f` in `L²`: `tendsto_eLpNorm_normed_convolution_sub` (Tau Ceti, `MeasureTheory/Function/Lp/ApproximateIdentity/Basic`). (iii) Split the work into files `Hormander/*.lean`: the weighted space and `N`; the claim 2; duality; regularity.

## Implementation notes
* Files: `Hormander/Weighted` (the measure `e^{-φ} dV`), `Hormander/Mollify` (compactly supported weak forms),
  `Hormander/Estimate` (cut-off, claim 2), `Hormander/Duality` (items 3 and 4), `Hormander.lean` (item 5).
* The weighted space is `volume.withDensity` (`wMeas`). `N` is defined as an orthogonal complement (`closedForms`), so it is closed by construction.
* Claim 2 is `weak_estimate`. The three limits `R → ∞` are `tendsto_integral_cutoff_sq`, `…_adjoint`, `…_curl`, and the cut-offs are
  `exists_cutoff_seq`, with `χₖ = 1` on `B(0, k + 1)` and derivatives `O(1/(k+1))`.
* Item 2 mollifies the unweighted equation (`weak_dbarAdj_unweighted`), so there is no commutator estimate.
* Item 4 extends the functional by Hahn–Banach and uses Riesz (`exists_inner_eq_of_bound`, copied from the project MR1655834).
