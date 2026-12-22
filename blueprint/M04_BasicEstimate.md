# M04 BasicEstimate — Morrey–Kohn–Hörmander on test forms
Depends on: M01, M03. `∂ⱼ, ∂̄ⱼ` are `wirtingerDeriv`, `conjWirtingerDeriv` in the direction `eⱼ`; `φⱼ = ∂ⱼφ`, `φ_{jk̄} = ∂ⱼ∂̄ₖφ`; `δⱼ f = ∂ⱼf - φⱼ f`; so `dbarAdj φ α = -∑ δⱼαⱼ`.

1. **Adjoint**: for `f` or `g` with compact support, `∫ (δⱼf) ḡ e^{-φ} = -∫ f conj(∂̄ⱼg) e^{-φ}`: indeed `(δⱼf)e^{-φ} = ∂ⱼ(f e^{-φ})` and `∂ⱼ ḡ = conj(∂̄ⱼg)`; integrate by parts. Conjugating and summing gives **integral_dbarAdj**.
2. **Commutator**: `∂̄ₖδⱼf - δⱼ∂̄ₖf = -φ_{jk̄} f` (second derivatives commute).
3. For test forms, `∫|δα|²e^{-φ} = ∑_{j,k}∫ δⱼαⱼ conj(δₖαₖ) e^{-φ}`. By 1 (conjugated), `= -∑ ∫ ∂̄ₖδⱼαⱼ conj(αₖ) e^{-φ}`, by 2 `= -∑∫ δⱼ∂̄ₖαⱼ conj(αₖ)e^{-φ} + ∑∫ φ_{jk̄}αⱼᾱₖ e^{-φ}`, and by 1 again
   `= ∑∫ ∂̄ₖαⱼ conj(∂̄ⱼαₖ) e^{-φ} + ∑∫ φ_{jk̄}αⱼᾱₖ e^{-φ}`.
4. Pointwise `∑_{j,k} ∂̄ₖαⱼ conj(∂̄ⱼαₖ) = ∑_{j,k}|∂̄ₖαⱼ|² - ½∑_{j,k}|∂̄ₖαⱼ - ∂̄ⱼαₖ|²` (expand the last square and use symmetry of the double sum; the left side is real after summation).
5. `∑_{j,k} φ_{jk̄}αⱼᾱₖ = levi φ z α(z) ≥ c∑|αⱼ|²`. (Levi form in coordinates: `leviForm` of Tau Ceti and `Finset.sum` expansion of `α = ∑ αⱼeⱼ`.)
6. Drop `∑|∂̄ₖαⱼ|² ≥ 0`: **basic_estimate**. All integrands are continuous with compact support.
Library: `conjWirtingerDeriv_wirtingerDeriv_eq_leviForm` (in the file) gives `∂̄ₖ∂ⱼφ = leviForm φ z eₖ eⱼ`; `leviForm` is antilinear in the *first* variable. The index order in 5 matters.

## Implementation notes
* Item 2 is `TauCeti.wirtingerDeriv_conjWirtingerDeriv_comm`.
* Item 3 is done termwise (`integral_delta_mul_conj_delta`), and item 4 pointwise on the real part after summation (`le_re_sum`),
  so no reality argument for the double sum is needed. `levi_eq_re_leviForm` (M01) is used for item 5.
* `conjWirtingerDeriv_wirtingerDeriv_eq_leviForm` is a copy from a Tau Ceti module which is not prebuilt.
