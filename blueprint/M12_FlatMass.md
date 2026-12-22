# M12 FlatMass — mass of `[W]` and the singularity (Section 4)
Depends on: M11, M09. `n = 0` trivial; `n = m+1`. `u = log|T|`.

1. **Small balls.** `ρ = ε/16`, `b` a fixed cut-off of `(ρ/8, ρ/4)`. Claim: `∫ u levi b(·-p) v ≤ C‖v‖²` for all `p`, `T`. By `levi_smul`/scaling it is enough to take `‖v‖ ≤ 1`, and `|levi b(·-p) v| ≤ C_b‖v‖²`.
   If `ρ/4 ≤ dist p w` for all `w ∈ W` (do not use `infDist`, which is `0` for `W = ∅`) then `T ≠ 0` on `B(p,ρ/4)` and the integral is `0` (M02(3)). Otherwise there is `w ∈ W` with `|p - w| < ρ/4`, and the support is in `B(w,ρ/2)`. In the chart at `w`, let `P(z) = y - γ(x)`, holomorphic on `U = {‖x‖<ρ,|y|<ρ}`, whose zeros are `W ∩ U`. `T = P g`, `g` holomorphic without zeros on `U`:
   apply `exists_eq_mul`-type division both ways, or: `T/P` extends by the one-variable removable singularity in `y`; simplest is `exists_eq_mul` with `Q = P`: `P = T q`, and `q ≠ 0`: off `W` clear, on `W` because `dP = T dq + q dT = q dT ≠ 0`. So `log|T| = log|P| - log|q|` a.e., and `∫ log|q| levi b(·-p) = 0`. Finally
   `|∫ log|P| levi b(·-p)| ≤ C_b∫_{‖x‖<ρ}∫_{|y|<ρ}|log|y - γ(x)|| dy dx ≤ C(n,ε)`, since `|y - γ(x)| < 2ρ` and `log|·|` is integrable on discs (`A` is measure preserving).
2. **leviMass_log_le_of_flat**: a finite set `p_1,…,p_N` in `B(0,r)` with `∑ b(· - pᵢ) ≥ 1` on `B(0,r)`. For admissible `χ`, `∑ b(·-z-pᵢ) - χ ≥ 0` is a test function, so `∫u levi χ ≤ ∑∫u levi b(·-z-pᵢ) ≤ NC‖v‖²`.
3. **singularity_bounds**. `K = ∫k`. The first inequality is M02(4). For the second let `u₁ = avg k' u/K'`, `k'` a cut-off of `(η/8, η/4)`. By 2 and M11(7), `0 ≤ levi u₁ ≤ C₁‖v‖²`. `u₂ = avg k u/K`. By Fubini `avg k' u₂/K' = avg k u₁/K`, and by M01(9) for `C₁‖x-z‖² - u₁`: `avg k u₁/K ≤ u₁ + C₁r₂²`. So
   `∫k'(ζ)(u₂ - u)(x+ζ)dζ ≤ C₁r₂²K'` for every `x`, and `u₂ - u ≥ 0` a.e. (first inequality). Let `dist(z,W) ≥ η`. On `B(z,η)`, `u` is smooth with `levi u = 0`, so `u₂ - u` is smooth with `levi ≥ 0` there, and M01(9) with the kernel `k'` gives `(u₂ - u)(z)K' ≤ ∫k'(ζ)(u₂-u)(z+ζ)dζ ≤ C₁r₂²K'`. So `C = C₁r₂²K`. If `W = ∅` the same proof works.
   (`T z ≠ 0` gives `T ≢ 0`; `log 0 = 0` is irrelevant as `z ∉ W`.)


## Implementation notes
* Small balls: the Levi form of the fixed cut-off is bounded by `B‖v‖²`; no scaling is used.
* `singularity_bounds`: the sub-mean value inequality for `avg k u - K u` is applied on
  `B(z, η/4)`, where `u = log |T|` is smooth; `u₂ - u ≥ 0` a.e. is not needed.
* Instance search for derivatives on `WithLp 2 (Cn m × ℂ)` and for `fderiv (fderiv χ)` on
  `Cn n` times out; these steps are done in lemmas stated for general spaces.
* `IsDefining.exists_ne_zero` and `IsDefining.ae_ne_zero` are stated here and reused in M13.
* In the chart, `q z ≠ 0` is the private lemma `quotient_ne_zero`; the plurisubharmonicity step of `singularity_bounds` is `avg_log_sub_le`.
