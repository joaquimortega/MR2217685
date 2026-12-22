# M17 MaximumPrinciple — sampling for `p = ∞`
Depends on: M16. Replaces Lemmas 6.3–6.7 of the paper.

1. **norm_le_of_isDominating.** Let `Q = T G`. If `Q z₀ = 0` there is nothing to prove. Let `τ > 0`, `g_τ = ½log(|G|²+τ²)`, `P_τ(z) = ∫g_τ(z+ζ)dμ(ζ)`: `C²` (differentiation under the integral, `μ` finite with bounded support) and `levi P_τ z v = ∫levi g_τ (z+ζ) v dμ ≥ 0`. Let
   `U(z) = Λ(z) + P_τ(z) - φ(z) - (c/2)‖z-z₀‖²`, `C²`. At every `z`, for the `v` of `exists_levi`, `levi U z v ≥ c - c/2 > 0`. So `U` has no local maximum (M01(6)), and its maximum on the compact ball `closedBall z₀ (R-ρ)` is attained on the sphere `‖z-z₀‖ = R-ρ`.
   *At `z₀`*: `Λ(z₀)+P_τ(z₀) = ∫h dμ`, `h(ζ) = log|T(z₀+ζ)| + g_τ(z₀+ζ)`, `μ`-integrable. By `circled` and Fubini `∫h dμ = ∫(mean over θ of h(e^{iθ}ζ))dμ(ζ)`, and for each `ζ` with `T(z₀+e^{iθ}ζ) ≠ 0` for a.e. `θ` (true: `T(z₀) ≠ 0`), `h ≥ log|Q(z₀+e^{iθ}ζ)|`, whose mean is `≥ log|Q z₀|` (Jensen: `log_norm_le_circleAverage_log_norm`, Tau Ceti). So `U(z₀) ≥ log|Q z₀| - φ(z₀)`.
   *On the sphere*: for `μ`-a.e. `ζ`, `x = z+ζ ∈ closedBall z₀ R` and `log|T x| + g_τ(x) ≤ log(|Q x| + τ|T x|) ≤ log(A+τB) + φ(x)`, `B = sup_{closedBall z₀ R}|T|e^{-φ}` (`T x ≠ 0` for `μ`-a.e. `ζ` by the field `ae_ne_zero`; needed because `log 0 = 0` in Lean). So `U(z) ≤ log(A+τB) + C - (c/2)(R-ρ)²`.
   Let `τ → 0`.
   (`ae_ne_zero` holds in M13 because `μ ≪ vol` and `volume_zeroSet`, and in M20 because `Γ` is countable.)
2. **fockNorm_top_le.** Constants: `b(r=1)`: `leviMass(log|T|) z 1 v ≤ C_W‖v‖²` (M12). Choose `N ≥ 0` with `C_W ≤ ½(m+N)V(1)`; so for the weight `φ_{z₀} = φ + N‖z-z₀‖²`, which is `IsWeight (m+N) (M+N)`, the hypothesis of `exists_extension` holds with `r = 1`, `c = ½`; let `C_E` be its constant for `p = ∞` (independent of `z₀`). Choose `R > ρ` with `8e^{C-(c/2)(R-ρ)²} < 1`, and `η₀ > 0` with `C_Eη₀e^{NR²} ≤ ¼`.
   Let `S = sup|F|e^{-φ}`, `0 < S < ∞` (if `S = 0` trivial), `s = sup_W|F|e^{-φ}`. Claim `s ≥ η₀S`. Otherwise choose `z₀` with `|F z₀|e^{-φ z₀} ≥ S/2` and `E` entire, `E = F` on `W`, `|E|e^{-φ_{z₀}} ≤ C_E sup_W|F|e^{-φ_{z₀}} ≤ C_Es ≤ C_Eη₀S`. `Q = F - E` vanishes on `W`: `Q = T G` with `G` entire (M09). On `closedBall z₀ R`, `|Q|e^{-φ} ≤ S + S/4 ≤ 2S`, and `|Q z₀|e^{-φ z₀} ≥ S/2 - S/4 = S/4`.
   By 1, `S/4 ≤ 2S e^{C-(c/2)(R-ρ)²}`, a contradiction. `K = 1/η₀`. (`c ≤ 0`: no `IsDominating`; `hc` is a hypothesis.)
Library: `AnalyticOnNhd.log_norm_le_circleAverage_log_norm` (`TauCeti/Analysis/Complex/JensenFormula`; check that it is prebuilt); `P_τ` is `C²` by `ContDiff.parametric_integral` with the compact set `closedBall 0 ρ`, `μ.restrict (closedBall 0 ρ) = μ`.
`0 ≤ ρ` follows from `ae_mem` and `isProbabilityMeasure`. For `φ + N‖z - z₀‖²` use `IsWeight.add_mul_norm_sub_sq`.

## Implementation notes
* The Levi form of `P_τ` is computed by differentiating twice under the integral sign; `C²` is `ContDiff.parametric_integral`.
* On a.e. circle, `T` does not vanish by `ae_ne_zero`, circledness and Fubini, and `T G` does not vanish because its zeros
  on a complex line through `z₀` are discrete.
* The constant is `N = |m| + 2C_W/V + 1`. The bound on the sphere is `integral_log_add_le`, and the extension of `F|_W` is
  `exists_small_extension`.
* For fixed `τ` the estimate is `log_norm_sub_le_of_isDominating`; `norm_le_of_isDominating` only lets `τ → 0`. In the sampling estimate the radius is `exists_radius_exp_lt` and the final contradiction is `not_exists_small_extension`.
