# M08 Flat — tubes and graphs (Section 3)
Depends on: Defs. Normal space at `w`: `N_w = (ker dT(w))ᗮ`, a complex line (`dT(w) ≠ 0`).

1. **Nearest points are normal**: if `w ∈ W` minimises the distance to `z` over `W` then `z - w ∈ N_w`. For `v ∈ ker dT(w)` there is a holomorphic curve `μ : D(0,δ) → W`, `μ(0) = w`, `μ'(0) = v` (implicit function theorem). `|μ(t) - z|²` is minimal at `t = 0`; differentiate along real and imaginary
   directions: `⟨v, z - w⟩ = 0`. (Mathlib: `IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt` gives it without curves: `z - w` is a combination of the real gradients of `Re T`, `Im T`, which span `N_w`.) `W` is closed, so nearest points exist if `W ≠ ∅`.
2. **norm_lt_dist_of_normal**: let `z = w + ν` and let `w₀` be a nearest point. `ν₀ = z - w₀ ∈ N_{w₀}`, `‖ν₀‖ ≤ ‖ν‖ < ε`; injectivity gives `w₀ = w`. So `w` is the unique nearest point (any other one is also nearest) and `‖ν‖ < dist z w'`.
3. **infDist_lt_iff** (Prop. 3.1): `⇒` nearest point and 1; uniqueness by injectivity. `⇐` `dist z w = ‖z - w‖ < δ`.
4. **exists_graph** (Prop. 3.2 (A)). Choose a unitary `A` with `A(0,1)` a unit vector `ν₀ ∈ N_w` and `A(x,0) ∈ ker dT(w)` (orthonormal basis of `ℂ^{m+1}` adapted to `N_w`). Put `t(x,y) = T(w + A(x,y))`.
   (a) *Zeros.* If `t(x,y) = 0`, `‖x‖ < ε`, then `‖x‖² + |y|² ≥ 2ε|y|`: for `0 < s < ε` and `e = y/|y|`, `w + sA(0,e)` has normal `ν = sA(0,e)`, so by 2 `s² ≤ ‖x‖² + |y - se|² = ‖x‖² + (|y| - s)²`; let `s → ε`. So, with `h(x) = ε - √(ε² - ‖x‖²) < ε`, either `|y| ≤ h(x)` or `|y| ≥ 2ε - h(x) > ε`.
   If `|y| < ε`: `2ε|y| ≤ ‖x‖² + |y|² ≤ ‖x‖² + ε|y|`, so `|y| ≤ ‖x‖²/ε`.
   (b) *Counting.* For `‖x‖ < ε` let `N(x)` be the number of zeros (with multiplicity) of `t(x,·)` in `|y| < ε`. Fix `x₀`, `a` with `‖x₀‖ < a < ε`; choose `ρ' < ρ''` in `(h(a), ε)`. For `‖x‖ < a` there is no zero on `h(a) < |y| < ε`, and Jensen's formula (`MeromorphicOn.circleAverage_log_norm`, or
   Mathlib's divisor form) gives `mean_{|y|=ρ''} log|t(x,y)| - mean_{|y|=ρ'} log|t(x,y)| = N(x) log(ρ''/ρ')`. The left side is continuous in `x` (nonvanishing continuous integrand on compact circles), `N` is integer valued and the ball `‖x‖ < a` is connected, so `N` is constant.
   `N(0) = 1`: by (a) with `x = 0` the only zero is `y = 0`, and `∂_y t(0,0) = dT(w)(ν₀) ≠ 0`. (Alternative: the argument principle in Tau Ceti, `Analysis/Contour`.)
   (c) So for each `x` there is exactly one zero `y = γ(x)`, and it is simple: `∂_y t(x,γ(x)) ≠ 0`. `γ` is continuous (a limit of zeros is a zero, compactness, uniqueness), and the holomorphic implicit function theorem at `(x,γ(x))` gives differentiability (the local solution agrees with `γ` by uniqueness and continuity).
5. **nonempty_graphChart**: restrict 4 to `‖x‖ < ρ ≤ ε/16`. `|γ(x)| ≤ ‖x‖²/ε ≤ ‖x‖/16`. On `‖x‖ < ε/4`, `|γ| ≤ ε/16`; Cauchy's estimate on balls of radius `3ε/16` (`Complex.norm_deriv_le…` on lines, or Schwarz) gives `‖Dγ‖ ≤ 1/3` on `B(0,ε/16)`, convex, so `γ` is `1`-Lipschitz there. `mem_iff` from 4.
`normal` (in `exists_graph` and `GraphChart`): `A(0,y) = y ν₀ ∈ N_w` by the choice of `A`.

## Implementation notes
* The hypersurface is closed, a holomorphic function on it is continuous, and its composition with a differentiable map into `W` is differentiable (`IsHolomorphicOn.differentiableAt_comp`); these are used by M10, M13 and M14.
* The coordinates `(x, y) ↦ w + A (x, y)` of a chart are `coordsCLM` plus a translation; they preserve volume (`measurePreserving_coords`). M09, M10, M12 and M14 use these lemmas.
