# M07 Gauge — local holomorphic gauges
Depends on: M05, M01. Paper: Lemma 5.2 ([BO-95]) and [Lin-01, Lemma 6], quoted. We may assume `z₀ = 0` (translate) and `M ≥ 0`.

Let `λ_{jk}(z) = ∂ⱼ∂̄ₖφ(z)`; `|∑λ_{jk}aⱼb̄ₖ| ≤ M'‖a‖‖b‖` by polarisation of the bound on the diagonal (`M' = 2M` suffices).
1. `m(z) = ∫₀¹ ∑ₖ ∂̄ₖφ(tz) z̄ₖ dt` is smooth. Since `d/dt[t ∂̄ⱼφ(tz)] = ∂̄ⱼφ(tz) + t∑ₖ(λ_{kj}(tz)zₖ + ∂̄ₖ∂̄ⱼφ(tz)z̄ₖ)`,
   `∂̄ⱼm(z) = ∫₀¹ (∂̄ⱼφ(tz) + t∑ₖ ∂̄ⱼ∂̄ₖφ(tz)z̄ₖ) dt = ∂̄ⱼφ(z) - βⱼ(z)`, `βⱼ(z) = ∫₀¹ t∑ₖ λ_{kj}(tz)zₖ dt`; and `∂ⱼm(z) = ∫₀¹ t∑ₖ λ_{jk}(tz)z̄ₖ dt = conj βⱼ(z)`.
2. `β = ∂̄(φ - m)` is a smooth closed form with `‖β(z)‖ ≤ M'‖z‖/2`. By `hormander` with weight `‖z‖²` (`c = 1`) there is a smooth `a` with `∂̄a = β` and `∫|a|²e^{-‖z‖²} ≤ C(n, M)`.
3. `G₁ = φ - m - a` is entire. `∂̄(m̄) = conj(∂m) = β`, so `G₂ = m̄ - a` is entire. Then `φ = G₁ + a + m = G₁ + a + conj G₂ + ā`, and taking real parts `φ = Re(G₁ + G₂) + 2 Re a`. Put `H = G₁ + G₂`, `q = φ - Re H = 2 Re a`.
4. `|levi q| = |levi φ| ≤ M‖v‖²`, and `∫_{B(0,2)}|q| ≤ C`. For `z ∈ B(0,1)`, M01(9) for `±q + M‖x - z‖²` and a fixed circled kernel supported in `B(0,1)`: `|q(z)|∫k ≤ ∫kζ(|q(z+ζ)| + M) ≤ C`.
Notes. Without coordinates `m(z) = ∫₀¹ (∂̄φ)(tz)(z) dt`. If `M < 0` replace it by `max M 0`.

## Implementation notes
* The primitive `m(z) = ∫₀¹ (∂̄φ)(tz)(z) dt` satisfies `2 Re m = φ - φ(0)`, so only `F = conj m` is used (`exists_primitive`):
  if `∂̄a = ∂̄F` then `H = φ(0) + 2 (F - a)` is entire and `φ - Re H = 2 Re a`. There is no second entire function `G₂`.
* The polarisation bound is `abs_polar_le`; the bound on `‖∂̄F‖` is `M‖z‖`.
* `exists_gauge_ball` gives one `H` for all the balls `B(z₀, R)`, with a constant that depends on `R`; `exists_gauge` is the case `R = 1`.
