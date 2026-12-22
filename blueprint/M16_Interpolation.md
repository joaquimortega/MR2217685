# M16 Interpolation (Theorem 1)
Depends on: M15, M06, M10, Montel.

1. **exists_extension_pointwise.** `η` from M15 for `ε, M`. Given the pair and `f, B`, let `F₀, g` be from M15 and `Φ = φ - L`, `levi Φ ≥ c‖v‖²`. For `0 < e ≤ 1` let `ψ_e = 2Φ + 2e‖z‖²`: `levi ψ_e ≥ 2c‖v‖²`. `|g|²e^{-ψ_e} ≤ C²sup B²e^{-2e‖z‖²}` is integrable. Let `u_e` be the solution of M06 (constants `κ, C` for `2c`, independent of `e`).
   `F_e = F₀ - T u_e` satisfies `∂̄F_e = T g - T∂̄u_e = 0`: entire; `F_e = F₀ = f` on `W`. For all `z₀`: `|T u_e|e^{-φ} ≤ |u_e|e^{-Φ}` (`norm_le`), and `√(1+‖z-z₀‖²) ≤ 2` on `B(z₀,1)`, `≥ ‖z-z₀‖` everywhere, so
   `∫_{B(z₀,1)}|T u_e|²e^{-2φ-2e‖z‖²} ≤ e^{2κ}∫|u_e|²e^{-ψ_e}e^{-κ√…} ≤ C∫|g|²e^{-2Φ}e^{-κ‖z-z₀‖} ≤ C∫B²e^{-κ‖z-z₀‖}`. Also `∫_{B(z₀,1)}|F₀|²e^{-2φ} ≤ C∫B²e^{-κ‖z-z₀‖}`. `weighted_submean` (`p = 2`, weight `φ + e‖z‖²`, bound `M+1`, a fixed kernel in `B(0,1)`):
   `(|F_e(z₀)|e^{-φ(z₀)})²e^{-2e‖z₀‖²} ≤ C∫B(ζ)²e^{-κ‖z₀-ζ‖}dζ`, with `C` independent of `e`. The right side is `≤ C sup B²`, so `F_{1/j}` is locally bounded; `TauCeti.montel` gives a subsequence converging locally uniformly to an entire `F`, `F = f` on `W`, and the pointwise bound passes to the limit.
2. **exists_extension.** Let `c', M', C₁` be from `exists_isRegularPair`, `η` from 1 for `ε, M'`, then `C` (constant `C₀`) from `exists_isRegularPair` for this `η`, then `κ, C` from 1. Given the data, take `φ', L`; `|φ' - φ| ≤ C₁`.
   *`p = ∞`*: `B` = the constant `e^{C₁}·traceNorm` (finite); the integral is `B²∫e^{-κ‖ζ‖}`.
   *`p < ∞`*: `q = p.toReal > 0`, `a(w) = |f w|e^{-φ'w}`, `κ' = min(κq/4, 1)`, `J(z) = ∫⁻_W a^q e^{-κ'‖w-z‖}dσ ≤ ∫⁻_W a^q dσ < ∞`. `trace_submean`: for `w ∈ W ∩ B(z,2)`, `a(w)^q ≤ C∫_{B(w,1)}a^q dσ ≤ Ce^{3κ'}J(z)`. So `B(z) = (C'J(z))^{1/q}` is admissible (measurable: `J` is continuous, by dominated convergence, or lower semicontinuous). `J(ζ) ≤ e^{κ'‖z-ζ‖}J(z)`, so
   `∫B(ζ)²e^{-κ‖z-ζ‖}dζ ≤ (C'J(z))^{2/q}∫e^{(2κ'/q-κ)‖z-ζ‖}dζ ≤ C''J(z)^{2/q}`. So `(|F z|e^{-φ'z})^q ≤ C J(z)`; integrate in `z`, Tonelli (`σ` s-finite): `∫J(z)dz = ∫_W a^q(w)(∫e^{-κ'‖w-z‖}dz)dσ = C∫_W a^q dσ`. Take `q`-th roots and replace `φ'` by `φ` (factors `e^{C₁}`).
3. **theorem1.** `limsup < 1` gives `b < 1` and `r > 0` with `density φ T z r ≤ b` for all `z`. For `v ≠ 0`, `leviMass φ z r v ∈ (0,∞)` (M11(6)), so `leviMass(log|T|) ≤ b·leviMass φ`; for `v = 0` both are `0`. `c = 1 - b`. Apply 2; `MemFock`: the norm is `≤ C·traceNorm < ∞`.
For `n = 0` pass `max M 0` to `weighted_submean`.
`n = 0` or `W = ∅` in 1: `F = 0`. `theorem1` is already derived from `exists_extension` in the scaffold.

## Implementation notes
* `exists_extension_pointwise` needs no separate case `n = 0` or `W = ∅`. The approximate solutions are built in
  `exists_approx_extension`, from `two_mul_le_levi_weight`, `setIntegral_sub_mul_le` and `sq_weighted_mul_integral_le`.
* `exists_extension` factors through `HasPointwiseExtension`, with one lemma for `p = ∞` and one for `p < ∞`.
  `J` (`decayIntegral`) is continuous because `J z ≤ e^{κ'‖z - ζ‖} J ζ`; Tonelli uses that the area measure is locally finite
  (`area_ball_le`). The module also imports `Norms`.
* The pointwise inequality inside `setIntegral_sub_mul_le` is `sq_norm_sub_mul_exp_le`. Integrability of exponential and Gaussian kernels is `integrable_exp_neg_mul_norm` (Tau Ceti's lemma) and `integrable_exp_neg_mul_norm_sq` (Mathlib's Gaussian).
