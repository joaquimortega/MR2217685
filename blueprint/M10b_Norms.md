# M10b Norms — comparison of norms and weights
Depends on: M11 (Kernel), M01. Shared by M13, M16–M20. In this Mathlib `eLpNorm f p μ = ∞` when `f` is not a.e. strongly measurable, so measurability must be proved each time.
1. **continuousOn, aestronglyMeasurable**: proved. **isHolomorphicOn_of_differentiable**: `F` itself is the local extension (`Differentiable.analyticAt`).
2. **fockNorm_rpow, traceNorm_rpow**: `eLpNorm_eq_lintegral_rpow_eNorm_toReal` (`p ≠ 0, ∞`), `‖x‖ₑ = ofReal x` for `x ≥ 0`, `ENNReal.ofReal_rpow_of_nonneg`, `(a^{1/q})^q = a`.
3. **…_le_of_abs_sub_le**: `e^{-φ} ≤ e^{C}e^{-ψ}` pointwise. `p = ∞`: `iSup` and `ENNReal.mul_iSup`. `p < ∞`: the private lemma `eLpNorm_le_const_mul` (the functions are a.e. strongly measurable by continuity, resp. 1). `p = 0`: both norms are `0`.
4. **isWeight_iff_of_contDiff**: M01(7) gives `∫φ levi χ = ∫ levi φ · χ`. `⇐` integrate. `⇒` if `levi φ z₀ v > M‖v‖²` then this holds near `z₀` (continuity); test with a cut-off supported there. Same for `m`.
5. **add_mul_norm_sub_sq**: `∫‖z-z₀‖² levi χ v = ‖v‖²∫χ` by M01(7) and `levi_norm_sub_sq`.

## Implementation notes
* Item 3 for `p < ∞` goes through the integral of the `p`-th powers (`fockNorm_rpow`).
* The suprema for `p = ∞` are `fockNorm_top`, `traceNorm_top`, with `ofReal_le_fockNorm_top` and `traceNorm_top_le_fockNorm_top`.
* The closedness of `W` and the continuity of holomorphic functions on `W` are proved in `Flat`.
