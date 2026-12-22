# M02 LogNorm — `log |F|` is plurisubharmonic
Depends on: M01. Paper: used silently (p. 80, `Υ_W` is a positive current). Write `u_δ = ½ log(|F|²+δ²)`, smooth, `levi u_δ ≥ 0`, decreasing to `log|F|` as `δ ↓ 0` (to `-∞` on the zero set).

1. **Lower bound.** Fix `z₁` with `F z₁ ≠ 0` and `R > 0`, and a circled kernel `k ≥ 0` with `k = 1` on `B(0,R)`, support in `B(0,2R)` (`exists_isCutoff`). By M01(9), `log|F z₁| ∫k ≤ u_δ(z₁)∫k ≤ ∫ k ζ u_δ(z₁+ζ) dζ`.
   With `S = sup_{B(z₁,2R)} u_1`, the functions `k (S - u_δ) ≥ 0` increase to `k(S - log|F|)` (value `∞` on the zero set), and their integrals are `≤ (S - log|F z₁|)∫k < ∞`. Monotone convergence (`lintegral`): the limit is integrable, so
   the zero set is null in `B(z₁,R)` and `log|F|` is integrable there. `R` is arbitrary: **locallyIntegrable_log_norm**, **volume_zeroSet**.
2. **integral_log_norm_mul_levi_nonneg**: `∫ u_δ levi χ = ∫ levi u_δ χ ≥ 0` (M01(7)). Dominated convergence as `δ → 0`: on the support of `χ`, `|u_δ| ≤ |log|F|| + |u_1|` a.e.
3. **…_eq_zero**: M01(7) with `u = log|F|`, smooth on `U`, and `levi_log_norm_eq_zero`.
4. **log_norm_mul_integral_le**: from the first display of 1 for the given `k` and `δ → 0` (dominated convergence as in 2).

## Implementation notes
* Item 1 uses Fatou's lemma on `k (S - u_δ)` (`ae_ne_zero_and_integrableOn`), not monotone convergence.
* Items 2 and 4 share one dominated convergence statement (`tendsto_integral_logReg_mul`).
