# M09 Division
Depends on: M08 (only `Defs` for item 1).

1. **exists_eq_mul**. On `U \ W` put `q = Q/T`. Let `w ∈ W ∩ U`. Choose complex linear coordinates `(x,y)` near `w` in which `∂_yT(w) ≠ 0` (any `ν` with `dT(w)ν ≠ 0`, complement `ker dT(w)`). `y ↦ T` has order `1` at `w`, so `AnalyticAt.exists_weierstrassDivision` (Tau Ceti, `Analysis/Complex/Weierstrass.lean`,
   `d = 1`) gives `Q = T q_w + r(x)` near `w` with `q_w`, `r` analytic. For each small `x` there is `y` with `T(x,y) = 0` (implicit function theorem; `y → y_w`), where `Q = 0`; so `r = 0` near `x_w`. Hence `Q = T q_w` near `w`. The germs `q_w` agree with `Q/T` off `W`, and `W` has empty interior
   (`dT ≠ 0` on it), so they are compatible: `q(z) := q_w(z)` at `z = w ∈ W`, `Q/T` elsewhere, is analytic on `U`, since near `w` it agrees with `q_w` off `W`, and at points `w'∈W` near `w` both `q_w(w')` and `q_{w'}(w')` are limits of `Q/T`.
2. **eq_zero_of_integrableOn**. Suppose `u w ≠ 0`; then `|u| ≥ a > 0` near `w`, so `1/|T|²` is integrable on some `B(w,r')`. In a chart `z = w + A(x,y)` (unitary, so measure preserving; `n = m+1`; here use only the implicit function theorem at `w`, no flatness) `W = {y = γ(x)}`, and `|T(w + A(x,y))| ≤ K|y - γ(x)|` near `0` (`T` is Lipschitz and vanishes at `(x,γ(x))`).
   So `∫∫ dy dx/|y - γ(x)|² < ∞` over a small product of balls. By Fubini for almost all `x` the inner integral is finite, but it contains a disc around `γ(x)`, where `∫ dy/|y|² = ∞` (polar coordinates; `not_integrableOn`-lemmas for `‖y‖^{-2}` in real dimension 2, or dyadic annuli of equal mass). Contradiction, as the set of `x` has positive measure (also for `m = 0`).

## Implementation notes
* The non-integrability of `‖y - c‖^{-2}` on a disc is Tau Ceti's `integrableOn_norm_sub_rpow_ball_iff_integrableOn_norm_rpow_ball` and `integrableOn_norm_rpow_ball_iff`.
* The chart coordinates and their derivative are the lemmas of `Flat` (`fderiv_comp_coords_apply`, `measurePreserving_coords`).
