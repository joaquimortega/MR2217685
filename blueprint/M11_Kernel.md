# M11 Kernel — averages and masses
Depends on: M02. `K = ∫k`. `V(r) = vol B(0,r)`.

1–2. The cut-offs are in M01 (item 12).
3. **contDiff_avg, levi_avg**: `avg k u z = ∫ k(x - z) u(x) dx`; differentiate under the integral (`HasCompactSupport.contDiff_convolution_right` / `ParametricIntegral`): `D²(avg k u)(z)(v,w) = ∫ u(x) D²[y ↦ k(x - y)](z)(v,w) dx`, and `D²[z ↦ k(x-z)] = D²k(x - z) = D²[y ↦ k(y-z)](x)`.
4. **IsWeight.levi_avg_mem**: 3 and `IsWeight` with the test function `y ↦ k(y - z)`.
5. **sub-mean for weights.** For a circled test `k`: `0 ≤ avg k φ z - Kφ(z) ≤ M r₂² K`. Approximate `φ` by the smooth `φ_ε = avg k_ε φ/∫k_ε` (`k_ε` cut-offs of radius `ε`), `φ_ε → φ` locally uniformly (`φ` continuous), `0 ≤ levi φ_ε ≤ M‖v‖²` by 4. Apply M01(9) to `φ_ε` and to `M‖x - z‖² - φ_ε`, let `ε → 0`. Gives
   **abs_avg_sub_le** (`0 ≤ M` is a hypothesis; for `n ≥ 1` it follows from `IsWeight`).
6. **leviMass_mem**. Upper: for admissible `χ`, `∫φ levi χ ≤ M‖v‖²∫χ ≤ M‖v‖²V(r)` (`M ≥ 0`: if `v ≠ 0`, `m∫χ₀ ≤ M∫χ₀` for some `χ₀ ≥ 0`, `χ₀ ≠ 0`; if `v = 0` all is `0`). Lower: `∫φ levi χ ≥ m‖v‖²∫χ` and cut-offs `χ` of `B(z,r)` with `∫χ → V(r)`. For `r ≤ 0` the ball is empty and both sides vanish.
7. **ofReal_levi_avg_log_le**: `levi (avg k log|T|) z v = ∫ log|T| levi χ` with `χ = k(· - z)`, admissible for `leviMass … z r₂`.
8. **leviMass_log_le**: for admissible `χ` on `B(z,r₁)`, `χ' = k(·-z) - χ ≥ 0` is a test function, so `∫ log|T| levi χ' ≥ 0` (M02(2)).
9. **leviMass_le_add**: let `χ` be admissible on `B(z,r₂)`, `r₃ > r₂`, `k₂` a cut-off for `(r₂,r₃)`. `χ ≤ k₂(·-z)` and `k ≤ k₂`, so by `IsWeight` `∫φ levi χ ≤ ∫φ levi k₂(·-z) = levi (avg k φ) z v + ∫φ levi (k₂-k)(·-z) ≤ levi (avg k φ) z v + M‖v‖²(V(r₃) - V(r₁))`; let `r₃ → r₂`.
10. **levi_avg_le_add**: for `r₀ < r₁` and a cut-off `k₀` of `(r₀,r₁)`: `levi (avg k φ) = ∫φ levi k₀(·-z) + ∫φ levi (k - k₀)(·-z) ≤ leviMass φ z r₁ v + M‖v‖²(V(r₂) - V(r₀))`; let `r₀ → r₁` (`leviMass` is finite by 6).


## Implementation notes
* The approximation in item 5 is used with a uniform error on a ball; no limit is taken.
* The lemmas on test functions, cut-offs, volumes of balls and the Levi form used by the later modules (`IsTest.comp_sub`, `IsCutoff.integral_mem_Icc`, `levi_sub`, `integral_mul_levi_sub`, `IsWeight.levi_inv_mul_avg_mem`, `IsWeight.leviMass_ne_top`) are collected in `Kernel`.
