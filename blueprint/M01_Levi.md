# M01 Levi — the Levi form and sub-mean value inequalities
Depends on: Defs, `TauCeti.Analysis.Complex.LeviForm.Basic` (sum rule, composition with a real function and with holomorphic maps, real parts).
Paper: used silently.

1. **levi_eq_re_leviForm**: `TauCeti.re_leviForm_apply`. The next rules follow from the rules for `leviForm` (search the file: add, smul, comp, re). `levi_smul`: sesquilinearity on
   the diagonal (`D²u` symmetric for `C²`).
2. **levi_norm_sub_sq**: `D²‖·-a‖²(v,w) = 2 Re⟨v,w⟩`, so the value is `(2‖v‖² + 2‖v‖²)/4`.
3. **levi_log_norm_eq_zero**: near `z`, `log|F| = Re (log (F/F z)) + log|F z|`, `F/F z` near `1`, principal branch; then `levi_re_eq_zero`.
4. **levi_half_log_nonneg**: for `u = g(|F|²)`, `g(s) = ½ log(s + δ²)`: by `levi_comp_analyticAt` it is enough to treat `F = id` on `ℂ` (or directly):
   `levi = g'(|F|²)|a|² + g''(|F|²)|F|²|a|²`, `a = dF(v)`, `= δ²|a|² / (2(|F|²+δ²)²) ≥ 0`.
5. **levi_exp_nonneg**: `levi (exp u) = e^u (levi u + |∂u(v)|²)`, i.e. `¼ e^u ((Du v)² + (Du iv)²) + e^u levi u`.
6. **levi_nonpos_of_isLocalMax**: `t ↦ u(z + t v)` has a local maximum at `0`, so its second derivative `D²u(v,v)` is `≤ 0`; same for `iv`.
7. **integral_mul_levi**: integrate by parts twice in the directions `v` and `iv` (`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` or
   `integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable`). `u` is only `C²` on `U`; replace it by `ψ u`, `ψ` a smooth cut-off equal to `1` near `tsupport χ` with support in `U`.
8. **le_circle_integral**: `w(t) = u(z + t v)` on `ℂ`, `C²` near the closed unit disc, `Δw = 4 levi u (z+tv) v ≥ 0`. Then `m(ρ) = ` circle mean of `w` is nondecreasing:
   Mathlib/Tau Ceti have the sub-mean value property for `C²` functions with `Δ ≥ 0` on balls (`ContDiffOn.subharmonicOn_of_laplacian_nonneg`) and circle means; the sibling MR1340337
   (`Calculus/Polar`) has `m'(ρ) = (2πρ)⁻¹ ∫_{D(0,ρ)} Δw`. Self-contained proof: let `h` be the Poisson integral of `w` on the circle (`Tau Ceti: Analysis/Complex/Poisson`); `w - h + ε|t|²` has
   positive Laplacian, so its maximum on the closed disc is on the circle; let `ε → 0`; `h(0)` is the mean.
9. **mul_integral_le_of_levi_nonneg**: for each `ζ ∈ B(0,R)`, (8) with `v = ζ`: `u z ≤ (2π)⁻¹ ∫ u(z + e^{iθ}ζ) dθ`. Multiply by `k ζ`, integrate in `ζ`, Fubini, and substitute `ζ ↦ e^{-iθ}ζ` (an isometry,
   volume preserving) using `circled`. `ζ ↦ k ζ u(z+ζ)` is continuous with compact support (`tsupport k ⊂ B(0,R)`).
10. **weighted_submean**. For `δ > 0` put `u_δ(x) = p(½ log(|F x|²+δ²) - φ x + M‖x - z‖²)`. Its Levi form is `≥ p(0 - M‖v‖² + M‖v‖²) = 0`, so by (5) `w_δ = exp u_δ` satisfies (9):
   `(|F z|²+δ²)^{p/2} e^{-pφ z} ∫k ≤ ∫ k ζ (|F(z+ζ)|²+δ²)^{p/2} e^{-pφ(z+ζ)} e^{pM‖ζ‖²} dζ`, and `e^{pM‖ζ‖²} ≤ e^{pMR²}` on the support. Let `δ → 0` (dominated convergence; the integrands are bounded on
   the compact support uniformly for `δ ≤ 1`).
11. **weighted_le_of_circle**: same function with `p = 1` and `x - z = t v`, so (8) gives the mean over the circle, `‖x - z‖² = ‖v‖²` there; let `δ → 0`. If `M < 0` the inequality is still what the proof gives.
12. **Cut-offs.** Mathlib's `ContDiffBump` on a general space is built from an arbitrary choice and cannot be shown to be circled. **exists_isCutoff**: with `r' = (r₁+r₂)/2` take
   `k ζ = Real.smoothTransition ((r'² - ‖ζ‖²)/(r'² - r₁²))`: smooth, a function of `‖ζ‖`, `= 1` for `‖ζ‖ ≤ r₁`, `= 0` for `‖ζ‖ ≥ r'`. **isCircledKernel**: direct. **integral_pos**: `k ≥ 1_{B(0,r₁)}`. Use these kernels wherever a radial bump is needed (M02, M03, M10).
