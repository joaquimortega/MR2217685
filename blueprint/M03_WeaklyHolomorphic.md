# M03 WeaklyHolomorphic
Depends on: Defs, `TauCeti…Wirtinger.WholeSpace` (`conjWirtingerDeriv`, `exists_contDiff_conjWirtingerDeriv_eq`, `differentiableAt_iff_conjWirtingerDeriv_eq_zero`).

1. **integral_mul_conjWirtingerDeriv**: `conjWirtingerDeriv f z v = ½(Df v + i Df(iv))`; integrate by parts in `v` and `iv` for the product `u χ` with compact support.
2. **exists_differentiable_ae_eq**. Let `ρ_ε` be normalised circled bumps (rescale `k ζ = smoothTransition (2 - ‖ζ‖²)`; `ContDiffBump` is not known to be circled, see M01(12)), `u_ε = ρ_ε ⋆ u`, smooth. `conjWirtingerDeriv u_ε z v = ∓∫ u(x) ∂̄_v[ρ_ε(z - ·)](x) dx = 0`, so `u_ε` is entire. For entire `h`, `ρ_δ ⋆ h = h`: on every circle
   `z + e^{iθ}ζ` the mean of `h` is `h z`, and `ρ_δ` is circled (Fubini as in M01(9)). Hence `u_ε = ρ_δ ⋆ u_ε = ρ_ε ⋆ u_δ = u_δ` for all `ε, δ`. So `u_ε = H` is independent of `ε`, and `u_ε → u` a.e. (or in `L¹_loc`:
   `ae_convolution_tendsto_right_of_locallyIntegrable` is for `ContDiffBump`, so use `L¹_loc` convergence or the Lebesgue differentiation lemma it rests on). Alternative: real and imaginary parts are weakly harmonic; use Tau Ceti's harmonic Weyl lemma, then `∂̄` of the smooth representative is `0`.
3. **norm_sq_antilinear, contDiff_antilinear, isClosedForm_dbar** (proved in the scaffold): the interface for M05, M06, M07, M15, which all have to produce a smooth closed `g : Cn n → (Cn n →L⋆[ℂ] ℂ)`.

## Implementation notes
* Weyl's lemma does not use mollifiers: `∫ u ∂̄χ = 0` gives that `u` is weakly harmonic (`Δφ = 2 ∑ⱼ ∂̄ⱼ(2∂ⱼφ)`), so the harmonic Weyl lemma of Tau Ceti
  (`WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq`) gives a `C²` representative `H`; integration by parts gives `∫ (∂̄H) χ = 0`, hence `∂̄H = 0`.
  The cut-offs of M01 are not needed.
* `isClosedForm_dbar` uses `TauCeti.conjWirtingerDeriv_conjWirtingerDeriv_comm`.
* The module also holds the helpers used by M04 to M07: `sum_smul_single`, `hasCompactSupport_wirtingerDeriv_apply`,
  `hasCompactSupport_conjWirtingerDeriv_apply`, `differentiable_sub_of_conjWirtingerDeriv_eq`, `IsClosedForm.contDiff_apply`.
  Continuity of `∂_v f` and `∂̄_v f` is `ContDiff.continuous_wirtingerDeriv_apply` and its conjugate, from Tau Ceti.
* `TauCeti…Wirtinger.WholeSpace` is imported where it is used, in `Hormander.lean`.
