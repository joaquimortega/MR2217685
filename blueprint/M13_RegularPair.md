# M13 RegularPair — the density hypotheses
Depends on: M12. `V(r) = vol B(0,r)`.

1. **exists_isRegularPair**. We may assume `c ≤ 1/2` (a larger `c` gives a stronger hypothesis) and `0 < m ≤ M` (else there is no weight unless `n = 0`, trivial: then `W = ∅`, all Levi forms vanish and `T` is a constant function on a point). Choose `r₁ < r` with `M(V(r) - V(r₁)) ≤ (c m/2)V(r₁)`, a cut-off `k` of `(r₁,r)`, `K = ∫k ≥ V(r₁)`.
   `φ' = avg k φ/K`, `L = avg k log|T|/K`. For all `z,v`: `levi(avg k log|T|) ≤ leviMass(log|T|) z r v ≤ (1-c)leviMass φ z r v ≤ (1-c)(levi(avg k φ) + M‖v‖²(V(r)-V(r₁)))` (M11 (7), (9); `levi (avg k log|T|) ≥ 0`), so
   `levi(avg k φ) - levi(avg k log|T|) ≥ c·m‖v‖²K - (c m/2)V(r₁)‖v‖² ≥ (c m/2)K‖v‖²`: `c' = cm/2`. `weight_mem`: M11(4). `log_mem`: `≥ 0` by M02(2), and `levi L ≤ levi φ' ≤ M‖v‖²` by the above: `M' = M`. `|φ' - φ| ≤ C₁` by M11(5).
   `norm_le`: `singularity_bounds` (trivial if `T z = 0`); `le_norm`: the same, `C = e^{C₂/K}`. Smoothness: M11(3).
2. **exists_isDominating**. The hypothesis for one `z` gives `v ≠ 0`, so `n ≥ 1`. Choose `r₂ > r` with `M(V(r₂)-V(r)) ≤ (c m/4)V(r)`, `k` a cut-off of `(r,r₂)`, `K = ∫k ≤ V(r₂) ≤ 2V(r)` (choose `r₂` so), `μ = (k/K) vol`, `φ' = avg k φ/K`, `Λ = avg k log|T|/K`, `ρ = r₂`. For the given `v` (normalise it by `levi_smul` and homogeneity of `leviMass`):
   `levi(avg k log|T|) ≥ leviMass(log|T|) z r v ≥ (1+c)leviMass φ z r v ≥ leviMass φ + c m V(r)‖v‖² ≥ levi(avg k φ) - (c m/4)V(r)‖v‖² + c m V(r)‖v‖²` (M11 (8), (6), (10)); divide by `K ≤ 2V(r)`: `c' = 3cm/8`.
   (`leviMass(log|T|)` is finite by `leviMass_log_le`; flatness is not assumed here.) `integral_le`: `levi φ' ≤ M`, so `∫φ'(z+ζ)dμ ≤ φ' z + M r₂²` (M01(9) for `M‖x-z‖² - φ'`). `IsWeight m M φ'`: M11(4) and M01(7). `circled`: `k` circled and `ζ ↦ aζ` is measure preserving.
`n = 0` in 1: `φ' = φ`, `L = log|T 0|`, `c' = 1`, `C = 1`.


## Implementation notes
* No case `n = 0` is needed: `IsDefining T` gives `T ≠ 0` somewhere and the averages work in all
  dimensions. `M` is replaced by `max M 0` (no sign of `M` is known when `n = 0`).
* In `exists_isDominating` one takes `C = C₁ = max M 0 * r₂²`, from `|φ` averaged `- φ| ≤ C₁`;
  no sub-mean value inequality is needed for `integral_le`.
* The domination hypothesis for the measure with density `k / ∫ k` is checked in `isDominating_kernelMeasure`.
