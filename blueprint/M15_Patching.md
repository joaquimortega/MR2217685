# M15 Patching (Section 5.3, Lemma 5.3)
Depends on: M14, M13, M03, M09. `n = 0` or `W = ∅`: `F = 0`, `g = 0`. Let `ρ, C_e` be the constants of M14 for `ε, M`. Let `N_t = {z : dist(z,W) < t}`.

1. **Covering.** Let `{w_i}_{i∈I} ⊂ W` be a maximal `ρ/8`-separated subset (Zorn; countable, locally finite). `β` a smooth cut-off, `β = 1` on `B(0,ρ/4)`, support in `B(0,ρ/2)`; `β_i = β(· - w_i)`, `S = ∑β_i`. Each point is in at most `N(n,ρ)` balls `B(w_i,ρ)`. `S ≥ 1` on `N_{ρ/8}`: `z` is within `ρ/8` of some `w ∈ W`, within `ρ/8` of some `w_i`.
   Let `h : ℝ → ℝ` be smooth with `h(s) = 1/s` for `s ≥ 1` and `h = 0` for `s ≤ 1/2`, `0 ≤ h ≤ 2`; `φ_i = β_i h(S)`. Smooth, support in `closedBall(w_i,ρ/2)`, `|φ_i| ≤ 2`, `‖∂̄φ_i‖ ≤ C`, and `∑φ_i = 1` on `N_{ρ/8}`.
2. **F.** `F_i` = extension of M14 at `w_i`. `F = ∑φ_iF_i` (each term is smooth on `ℂⁿ`, being `0` off `B(w_i,ρ/2)`; locally finite sum). If `φ_i(z) ≠ 0` then `B(w_i,1) ∩ W ⊂ B(z,2)`, so M14 applies with the bound `B z` for that `z`: `|F_i(z)|e^{-φ(z)} ≤ C_eB(z)`, `|F z|e^{-φ z} ≤ 2NC_eB z`. On `W`: `F z = ∑φ_i(z)f(z) = f z`.
   `F_i` is chosen once, independently of `z`: M14 is applied with `B_i = sup_{W∩B(w_i,1)}|f|e^{-φ}` (bounded by `B(w_i) < ∞`), and `B_i ≤ B z` whenever `|z - w_i| < 1`.
3. **∂̄F** `= ∑F_i∂̄φ_i`.
   *(a)* On `ℂⁿ \ N_{ρ/16}` put `g = T⁻¹∂̄F`. *(b)* On `N_{ρ/8}`, `∑∂̄φ_i = 0`. For `w ∈ W`, and `z ∈ B(w,ρ/8)`, choose `j` with `|w - w_j| < ρ/8`: `∂̄F(z) = ∑_i(F_i - F_j)(z)∂̄φ_i(z)`. If `∂̄φ_i ≠ 0` somewhere on `B(w,ρ/8)` then `|w - w_i| < 5ρ/8`, so `B(w,ρ/4) ⊂ B(w_i,ρ)∩B(w_j,ρ)`, and `F_i - F_j` is holomorphic there and vanishes on `W`: `= T q_{ij}` (M09). So `∂̄F = T g`, `g = ∑q_{ij}∂̄φ_i`
   smooth on `B(w,ρ/8)`. These local `g`'s agree with `∂̄F/T` off `W`, which has empty interior (dense complement), so by continuity they define a global smooth `g` with `∂̄F = T g`. Closed: off `W`, `T⁻¹` is holomorphic and `∂̄∂̄F = 0`; by continuity everywhere.
4. **Bound.** `η = ρ/64`. If `dist(z,W) ≥ η`: `le_norm` gives `e^{L z} ≤ C₀|T z|`, so `|g z|e^{L z - φ z} ≤ C₀|∂̄F z|e^{-φ z} ≤ C B z`. If `dist(z,W) < η`: by `infDist_lt_iff` there is `w ∈ W` with `ν = z - w ∈ N_w`, `‖ν‖ < η`. `N_w` is a complex line; take a unit `e ∈ N_w`, `v = 4ηe`, `z_t = z + t v`. For `|t| ≤ 1`, `z_t ∈ B(w,ρ/8)`
   (`5η < ρ/8`). For `|t| = 1`: `z_t - w = ν + t v ∈ N_w` has norm in `[3η, 5η]`, `5η < ε`, so by `norm_lt_dist_of_normal` every point of `W` is at distance `≥ 3η` from `z_t`. So `|q_{ij}(z_t)|e^{(L-φ)(z_t)} ≤ C₀|F_i - F_j|e^{-φ}(z_t) ≤ 2C₀C_eB'`, where the bound of `F_i, F_j` is by `B_i, B_j ≤ B z`
   (`|z - w_i| < 1`). `levi(φ - L) ≤ M‖v‖²`, so `weighted_le_of_circle` on the ball `B(w,ρ/8)` with weight `φ - L`: `|q_{ij}(z)|e^{(L-φ)(z)} ≤ e^{16Mη²}2C₀C_eB z`. Sum over the at most `N` indices `i`, with `‖∂̄φ_i‖ ≤ C`. (`C₀` may be replaced by `max(C₀,0)`.)

## Implementation notes
* `Patching/Cover.lean` has the net, the counting bound and the partition of unity; `Patching.lean` collects the data in `PatchData`.
* `N_t` is used as `∃ a` in the net with `dist ≤ t`, not through `infDist`, so `n = 0` and `W = ∅` need no separate case.
* The partition is produced with its sum property for every finite set of centres containing the relevant ones; no `finsum`.
* The global `g` is `T⁻¹∂̄F` off `W` and its limit from the complement on `W` (`exists_eq_smul_of_local`).
* `η = ρ/64` and `v` has norm `ρ/16 = 4η`, as above.
* `near`, `mem_near` and `dbar_F_eq_sum` handle the finite sums over centres; `norm_sum_mul_le` gives the three bounds by counting. The circle in the normal line is `exists_normal_circle`. `levi_sub` is in `Kernel`.
