# M18 Sampling (Theorem 2)
Depends on: M17, M10.

1. **sampling_of_isDominating.** `φ` is `C²` (field of `IsDominating`) and `IsWeight m M`, so `m‖v‖² ≤ levi φ ≤ M‖v‖²` pointwise (M01(7) and test functions concentrating at a point).
   *Upper inequality*: `lintegral_area_le` for `p < ∞`; for `p = ∞`, `traceNorm ≤ fockNorm` trivially.
   *Lower inequality, `p = ∞`*: M17(2).
   *Lower inequality, `p < ∞`*. Let `e = c/2`, `φ_e = φ + e‖z‖²`. It is `IsWeight (m+e) (M+e)` and `IsDominating (c/2) (C+eρ²) ρ`: `∫‖z+ζ‖²dμ = ‖z‖² + ∫‖ζ‖²dμ ≤ ‖z‖²+ρ²` (`∫ζ dμ = 0` by `circled` with `a = -1`), and `levi φ_e + c/2 = levi φ + c` for unit `v`. Let `K_∞` be the constant of M17(2) for `φ_e`.
   `F ∈ BF^p_φ` satisfies `sup|F|e^{-φ} < ∞` (`weighted_submean`). Fix `z` and let `f_z(w) = F(w)e^{2e⟨z,w⟩ - e‖z‖²}` (`⟨z,w⟩` linear in `w`), so `|f_z(w)|e^{-φ_e(w)} = |F(w)|e^{-φ(w)}e^{-e‖z-w‖²}` and `f_z ∈ BF^∞_{φ_e}`. At `w = z`: `|F z|e^{-φ z} ≤ K_∞ sup_{w∈W}|F w|e^{-φ w}e^{-e‖z-w‖²}`.
   By `trace_submean`, and `‖z-w‖² ≥ ½‖z-ζ‖² - 1` for `‖w-ζ‖ < 1`: with `q = p.toReal`, `(|F z|e^{-φ z})^q ≤ C∫_W(|F|e^{-φ})^qe^{-(qe/2)‖z-ζ‖²}dσ(ζ)`. Integrate in `z`, Tonelli.
2. **exists_sampling_constant.** `exists_isDominating`, 1 for `φ'` and `T`, and `|φ'-φ| ≤ C₁`: all norms change by factors `e^{±C₁}`; `MemFock φ p = MemFock φ' p`.
3. **theorem2.** `liminf > 1` gives `b > 1` and `r > 0` with `density φ T z r > b` for all `z`; by definition of the supremum there is `v ≠ 0` with `leviMass(log|T|)/leviMass φ > b`, and `leviMass φ ∈ (0,∞)`. If `b = ∞` replace it by `2`. `1 + c = b`.
`theorem2` is already derived from `exists_sampling_constant` in the scaffold. Use M10b for the norms and for the pointwise bounds.

## Implementation notes
* `∫‖z + ζ‖² dμ = ‖z‖² + ∫‖ζ‖² dμ` is proved with `ζ ↦ -ζ` and the parallelogram law.
* The added weight is written `(c/2)‖z - 0‖²`, the form of `IsWeight.add_mul_norm_sub_sq`.
* The module also imports `Area` and `Norms`.
* The identity for `∫‖z + ζ‖² dμ` is `integral_norm_add_sq`; finiteness of the Gaussian integral is `integrable_exp_neg_mul_norm_sq` (M16).
