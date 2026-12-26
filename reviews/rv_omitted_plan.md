# Review of `M21_Omitted.md` and of the statements in `Omitted/`

Independent review, before any Lean proof. Severity: **blocker** (false statement, or a step without repair), **major** (missing argument, false step with a repair, or work that is not in the plan), **minor**.
The steps checked on paper are named in each part. The statements were compared with the print (pp. 87–89, 97–104). The two statements proposed in S-1 and S-2 were elaborated with `sorry`, not proved. Numerical check of formula (3) extended to `n = 2, 3, 4`, two geometries each (`scratch/rv/newton3.py`; both sides agree to 12 digits).

## Verdicts

| Part | Verdict | Estimate in the plan | Referee's estimate | Main saving |
|---|---|---|---|---|
| A | correct after A-1 (one false inequality) | 700 | 900–1000 | Montel and Ascoli of TauCeti, `unifIntegrable_of_eLpNorm_le` |
| B | correct | 450 | 400–450 | `theorem2` gives 6.7 in a few lines |
| C | correct | 400 | 300–350 | copy of the private Gaussian argument of `Sampling.lean` |
| D sampling | correct; neither separation nor sub-mean values are needed | 300 | 250–300 | D-3 |
| D interpolation | correct, also for `p = 1` and `p = ∞` | 900 | 1200–1400 | expose two private theorems of `Twisted.lean` (D-1) |
| E | correct; order of the constants correct | 1000 | 700–800 | the counting condition of `Sequences/Density.lean` replaces the Riemann sums (E-1, E-2) |
| N | correct, constants correct | 1200 | 600–700 | TauCeti has the area formula for graphs and the Newtonian kernel (N-1, N-3); shorter proof of N2 (N-2) |
| Lean statements | all true as written, none vacuous; one omission (S-1) | | | |

No blockers. Majors: A-1, D-1, D-2, N-2, S-1. Large savings (not defects): E-1, N-1.

## A. Weak limits
Checked: A0, A1 (the constants do not depend on `k`), A2 steps 1–6, the equivalence (F) ⇔ (R) with the same `ε`, and that (R) passes to the limit.

* **A-1, major (false inequality, easy repair). Step 7**, "`|S_k(z)| ≥ c·dist(z,W_k)` for `|z| < R`". False: `W_k` may be empty or go to infinity, so `dist(z,W_k)` is not bounded in `k`, but `|S_k| ≤ e^{C_R}` on `B(0,R)`. (In Lean also `infDist z ∅ = 0`.)
  Repair: `|S_k(z)| ≥ c·min(dist(z,W_k), ε/2)`, with "distance `≥ η`" always written `∀ w ∈ zeroSet T, η ≤ dist z w`, as in `singularity_bounds`. For `dist ≥ ε/2` use step 2, for `dist < ε/2` step 5. In the integral, a ball of radius `ρ/8` of the cover
  either has all its points at distance `≥ ρ/8` from `W_k` (integrand bounded), or lies in `B(w,ρ/2)` with `w ∈ W_k`, and there the chart applies.
* **A-2, minor. Step 3**: no limit point `z` is needed: `S_k → S` uniformly on `B̄(0,2ε)`, so `|S(z_k)| ≥ c/2` for large `k`.
* **A-3, minor. `n = 0`**: `nonempty_graphChart` and the normals need `n ≥ 1`. For `n = 0`, `W = ∅` (`zeroSet_eq_empty_of_dim_zero`, private in `Area.lean`), and the statement is trivial.
  `IsWeight` does not give `0 ≤ M` if `n = 0`; A0 and `abs_avg_sub_le` need `max M 0`.
* **A-4, minor. A0** uses `exists_entire_approx` and copies `mul_integral_le_of_gauge`, both private in `Gauge.lean` and the second only for the unit ball. Best: state it for `B(0,R)` in `Gauge.lean`, public, with `H` chosen before `R`: `∃ C : ℝ → ℝ, ∀ φ …, ∃ H, … ∧ ∀ R, ∀ z ∈ ball 0 R, |φ z - (H z).re| ≤ C R`. D3 needs it too (radius 3).
* **A-5, minor.** B2 needs more than `lemma63`, `lemma64`: the gauges and the local uniform convergence. State these strong forms as separate theorems from the start.

Library: `TauCeti.montel`; `TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn` (`Topology/ContinuousMap/Ascoli`, gives A1 directly); `TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le` (`Analysis/Complex/UniformLimit`, convergence of `dS_k`); `unifIntegrable_of_eLpNorm_le` (TauCeti, L² bound ⇒ uniform integrability) with Mathlib's
`tendsto_Lp_finite_of_tendsto_ae`; in the project `norm_lt_dist_of_normal`, `exists_forall_dist_le`, `sub_mem_orthogonal_of_forall_dist_le`, `log_norm_mul_integral_le`, `integral_mul_levi` with `levi_re_eq_zero`.

## B. Lemmas 6.5–6.7
Checked: the order `r'' < r < r'`, `r ≥ r₀`; the direction of every inequality; the quotient `(1+η)`; that a lower bound for all `r' > r₀` gives the bound of the `liminf`; B2 with two different gauges (for `φ` and for `T`) and one sequence `a_k`; `V = ∅` and `n = 0`.

* **B-1, minor. "Converge pointwise, hence uniformly on the sphere"** has no lemma in the library. Shorter than polarization: only an upper bound of the right side is needed. For a non-negative form `Q_k`, `Q_k(v_k) ≤ (1+s)Q_k(v) + (1+1/s)Q_k(v_k-v)` and `Q_k(u) ≤ |u|²∑_jQ_k(e_j)` (up to a factor `n`), where `∑_jQ_k(e_j)` converges.
  On the left side `|Q_k(v_k)-Q_k(v)|` is controlled in the same way with the bound `M|u|²∫k''`.
* **B-2, minor.** The step `leviMass ψ z r'' v ≤ ∫ψ levi(k'')v` for a weight is not in the library (`levi_avg_le_add` is the other inequality). It is the proof of `leviMass_log_le` with `IsWeight.le_integral`.
* **B-3, minor.** `leviMass φ z r (cv) = |c|² leviMass φ z r v` and `leviMass (u(·+a)) z r v = leviMass u (z+a) r v` are used but not in the library (about 25 lines).

## C. Lemmas 6.8, 6.9
Correct. The proof of 6.8 uses nothing about `W`, so it is right that `lemma68` has no hypothesis on `T`.

* **C-1, minor.** `fockNorm_top_lt_top` (for `g ∈ BF^∞_φ`) assumes `φ` of class `C²` and is private; `weighted_submean` also needs `C²`. Replace first `φ` by the smooth `φ' = k*φ/∫k` with `fockNorm_le_of_abs_sub_le`; an analogous line for `seqNorm` is needed. The plan does not mention this.
* **C-2, minor.** `ofReal_le_lintegral_gaussian` (private) is the same argument for `traceNorm`. State it for an abstract supremum over a set, and use it for both.

## D. The Claim of p. 104
D1, D2 and D3 are correct. The points mentioned as risks:
*reproducing formula*: `F ∈ BF^∞` is enough, `X_RF` has compact support, and the constant `C` in `η = C/N` does not depend on `N`; *linearity*: true for `Pg = g - u`, `u` the canonical solution, which is unique; *`Cη ≤ 1/2`*: this `C` depends on `C₁`, `c`, the separation and `p`, not on `N` (the constant `C₂` and the bound of `‖G‖` may depend on `N`, harmless);
*`G(·,λ) = ∑_iF_λ(ζ_i)e_i`* holds for `λ ∈ Γ₂` only, and only this is used; *`p = ∞`* works in each step with suprema; *convergence*: `|G_i(w)|e^{-φ₂(w)} ≤ C‖G_i‖_p ≤ C'` and `∑_ie^{-c|z-ζ_i|} ≤ C`, so the sum converges locally uniformly, and there is no problem of measurability.

* **D-1, major (interface).** D3 step 2 needs orthogonality, for the linearity of `P`. The public `exists_localized_solution` does not say that `u` is canonical. The two theorems needed, `exists_canonical_solution` and `localized_estimate`, are private in `Twisted.lean`.
  Repair: a new public theorem in `Twisted.lean`, say `exists_canonical_localized_solution`, with the conclusion of `exists_localized_solution` and the orthogonality clause of `exists_canonical_solution`; derive `exists_localized_solution` from it, with its statement unchanged (it is listed in the README). Prove uniqueness (the difference of two canonical solutions is entire and orthogonal to itself). The weight there is `e^{-φ}`: apply it to `2φ₁'`, `φ₁'` smooth near `φ₁`, constant `c = 2m`.
  Also private: `sq_weighted_mul_integral_le` (`Interpolation.lean`), the step from the localized `L²` bound to the pointwise one.
* **D-2, major (size). Step 1** (open mapping theorem) is one line in the plan and about 150 lines in Lean: `BF^p` as a closed subspace of `L^p` for all `1 ≤ p ≤ ∞` (`exists_entire_subspace` and TauCeti's `weightedBergmanSpace` have `p = 2` only), `ℓ^p_{φ₁}(Γ₁)` as `lp`, the restriction as a bounded map (here the separation is used), and
  `ContinuousLinearMap.exists_preimage_norm_le`. The same closedness gives the convergence in step 4. With the partition of unity, the Riemann sum, and the two cases `p < ∞`, `p = ∞` of the `ℓ^p` estimates, 1200–1400 lines are more realistic than 900; the cap of 1800 is adequate.
* **D-3, minor (simplification of D1).** The proof needs no sub-mean values and no separation. (⇐), `p < ∞`: by Tonelli almost every slice `F(·,w)` is in `BF^p_{φ₁}`; `∑_γ∫dw|F(γ,w)|^p… ≤ K₁^p‖F‖^p < ∞`, so every slice `F(γ,·)`, `γ ∈ Γ₁`, is in `BF^p_{φ₂}`. This gives both inequalities.
  (⇒): with `f₀, g₀ ≠ 0`, the first inequality gives `‖f₀‖_{Γ₁}, ‖g₀‖_{Γ₂} ≠ 0`, the second one that they are finite; then fix one factor. This also covers empty `Γ_j`. (Tonelli for sums needs `Γ_j` countable, here from the separation.)
* **D-4, minor. "Take `g ≠ 0` in `BF^p`"**: the Lean results hold for all `0 < p ≤ ∞` without conditions (the restriction of N-17 is only in the paper). Use `exists_extension` at one large scale `r` for the point `T(x) = x 0` (`isDefining_coord`, `isUniformlyFlat_coord`): by `leviMass_log_line`, with `count ≤ 1`, and `IsWeight.leviMass_mem`,
  the density at scale `r` is `≤ (π/2)/(mπr²)`. No `upperDensity` is needed. About 40 lines.
* **D-5, minor. The limit with `X_R`**: the decomposition into pieces is not needed. Apply the localized estimate once, to `F∂̄X_R`, with centre `z`: `∫_{||ζ|-R|<1}e^{-κ|ζ-z|}dζ → 0`; near `z`, `u_R` is holomorphic for large `R`.
* **D-6, minor.** Index the points by `(m,l)`, not by the set of the `ζ_{m,l}`: they may coincide for different `m`.
* **D-7, minor. Riemann sum**: TauCeti's `norm_setIntegral_smul_sub_sum_measureReal_smul_le` (`Analysis/Complex/Quadrature`) bounds such an error for holomorphic functions, `O(1/N)`.

## E. The example of N-35
Checked: disjoint supports, scaling of `𝓛`, `𝓛P_{zw̄} = iz e^{i Re w}`, `𝓛P_{ww̄} = -Re(z²e^{i Re w})/2`, `κ`, the mean over the ball (`|z-a_k| < R_k` there, so `χ = 1`), `n_Q` and the common grid, the order `δ; c; s; r; R` (`N` after `s`), and `liminf_r inf_z D ≤ sup_k D(W,(a_k,0),R_k)`.

* **E-1, large saving (a much shorter proof of 5).** `exists_isDominating_lines` and `sampling_of_isDominating` have exactly what is needed. The hypothesis is `(1+c')·det ≤ count Γ (x 0) r/(2r²)·(leviMatrix φ x 1 1).re`, that is `#(Γ∩D(z,r)) ≥ 2r²(1+c')S(x)`. No areas of sections and no function `A`: count the squares contained in `D(z,r)`,
  `#(Γ∩D(z,r)) ≥ (2/π)(1+c)m_*·π(r-√2s)²`, `m_* ≥ S(x) - C(r)/R`. The constants depend only on `m, M, c', r`, not on `R`. It also gives all `p` at once.
* **E-2, minor (6 in the same way).** `tsum_sections_le` (private) bounds the sum of the areas of the sections of `B(x,ρ)` by `(πr²)⁻¹∫_{B(x,ρ+r)}#(Γ∩D(·,r))`. With the upper count `≤ (2/π)(1+c)(1+C/s²)m^*·π(r+√2s)²` one gets the bound of `D(W,(a_k,0),R_k)` for fixed `r, s` and `k → ∞`. Then `s` and `r` must also satisfy
  `(1+c)(1+C/s²)(1+√2s/r)²(1-κθ) < 1-κθ/2`: choose `r` after `s`, as in the plan. Make `tsum_sections_le` and `ofReal_tsum_integral_le` public.
* **E-3, minor (4).** Take an explicit function in place of `m_Q = sup_wS`: `m(z) = 1 - δ²|z_k|²/(1+δ|z_k|²/2)` if `|z_k| < 1` for some `k`, `m = 3/2` elsewhere. By 2, `S(z,w) ≤ m(z)` for all `w`, which is all that is used. No supremum over `w` and no attainment.
* **E-4, minor (1).** Bounds of the derivatives of `P`: write `P = Re(p(z)e^{i Re w})`, `p(z) = 2χ(|z|²)z²` of compact support. The bounds follow from those of `p`; no periodicity argument.

## N. The Newton potential
The constants are right (print, p. 88): `π·c(N)·(N-1)!·2^{N-1} = (N-2)!/(2π^{N-1})`, for `N = n+2` this is `n!/(2π^{n+1})`. N2 with the unit normal is right, and for `n = 0` it agrees with `integral_log_norm_mul_levi_one`.

* **N-1, large saving (N1 exists).** TauCeti, `MeasureTheory/Function/AreaFormula/Graph`: `LocallyLipschitzOn.lintegral_graph_image_eq_lintegral_sqrt_det_mul`, for graphs in `WithLp 2 (E × F)` and `μHE[finrank ℝ E]`, any codimension; also `Integral.lean`, `integral_image_eq_integral_normDet_fderiv_smul`. Do not reprove it.
  Only `√det(1+a†a) = 1+|a|²` is left, for a complex linear `a : ℂᵐ → ℂ` seen as real (about 40 lines). (`Graph` is not compiled in the shared build, `Integral` is.)
* **N-2, major (N2: hidden work, and a shorter proof).** `W` is not flat here, so `GraphChart`, `isLocallyFiniteMeasure_area` and `integral_log_mul_levi_eq_of_chart` do not apply. The plan does not count the charts from `exists_implicit`, the local finiteness of the area, or the integration by parts in `x` with the change of variables `y ↦ y+γ(x)`.
  Shorter: both sides are quadratic forms in `v` with the parallelogram law. Fix `w₀ ∈ W` and `v`, `ν₀` normal at `w₀`, `η > 0` small. The three directions `ν₀, ν₀ ± ηv` are transversal to `W` at `w₀`, and `2η²Q(v) = Q(ν₀+ηv) + Q(ν₀-ηv) - 2Q(ν₀)`. For a transversal direction `u` take unitary coordinates `(x,y)` with **`y` along `u`**
  (not along the normal): `W` is `y = γ(x)`, only `∂_y∂̄_yχ` appears, and Fubini with the one-variable formula gives `(π/2)|u|²∫χ(x,γ(x))dx`; by N1 this is the right side, as `|⟨u,ν⟩|²(1+|γ'|²) = |u|²`. No change of variables and no integration by parts in `x`. Use a `χ` supported in the intersection of the three charts.
* **N-3, minor (N3 is mostly in TauCeti)**, `Analysis/PDE/FundamentalSolution/Euclidean`: `integral_laplacian_mul_newtonianKernel_sub`, `laplacian_newtonianKernel_convolution`, `contDiff_newtonianKernel_convolution` (`ΔU_h`), `setAverage_ball_newtonianKernel_sub_lt` (`newtonDifference < 0` in the ball),
  `setIntegral_ball_newtonianKernel_sub_of_le_norm_sub`, `integral_newtonianKernel_mul_radial` (`U_h = |·|^{2-2n}` outside the support). They are for `EuclideanSpace ℝ (Fin d)`: a linear isometry `Cn N ≃ EuclideanSpace ℝ (Fin (2N))` and the transfer of `Δ`, volume and balls are needed (about 80 lines).
* **N-4, minor.** The limit `h₁ → δ₀` is not needed: if the support of `h₁` is in `B(0,ρ₁)`, `ρ₁ < dist(z,W)`, then `h₁*log|T|(z) = log|T(z)|` (mean value; `mul_integral_le_of_levi_nonneg` for `±log|T|`) and `U_{h₁} = |·|^{2-2n}` on `W - z`.
  In the limit `h₂ → 1_B/V` use `U_{h₂} ≤ C` near `W ∩ B̄(z,r)` and dominated convergence; "monotone" is not needed.

## Lean statements
| Statement | Faithful | True in the edge cases | Remarks |
|---|---|---|---|
| `LeviTendsto`, `IsWeakLimit`, `IsDetermining`, `IsSeparatedSet`, `lineSet` | yes (N-20) | yes: `log\|T\|` is locally integrable unless `T ≡ 0`, excluded | S-3 |
| `surfaceArea` | yes | `n = 0`: `μHE[0] = μH[0]`, the counting measure | |
| `newtonDifference` | yes, `Γ_r/c(n)` | the exponent is an integer, real subtraction; at `ζ = z`, `0^{negative} = 0` and the value is `> 0` | S-4 |
| `lemma63`, `lemma64` | yes | `n = 0`, `V = ∅`, `W = ∅` | |
| `lemma65` | yes; `W` flat not needed | `n = 0`: `0 ≤ 0` | |
| `lemma66` | yes | `W = ∅` or `n = 0`: the hypothesis is false, as it should | `V = ∅` in `K*` is necessary |
| `lemma67` | yes, for flat `V` | `n = 0`: density 0 | S-5 |
| `lemma68` | yes, more general | `W = ∅`: the hypothesis is false | |
| `lemma69` | yes, `0 < p ≤ ∞` | `A = ∅`: the hypothesis is false | |
| `claim_sampling` | yes | `Γ_j = ∅`: both sides false | S-6 |
| `claim_interpolating` | yes, with `Γ_j ≠ ∅` | both `hne` are necessary | S-6 |
| `lowerDensity_not_necessary` | yes | not vacuous: conjunction of existence statements, all proved in E | |
| `lelongPoincare` | yes (N-01) | `W = ∅`: both sides 0; `‖fderiv ℂ T ζ‖ ≠ 0` on `W` | |
| `prop41` | only the first formula | `hz` and `ζ ≠ z` are necessary; outside the ball the difference is 0 | S-1 |

* **S-1, major (omission). `prop41`** is called "Formula (3) and Proposition 4.1", but the second assertion of the proposition, `√-1∂∂̄s_r = Θ_W - Θ_W * 1_B/Vol(B)` (with the `π` of N-01), is not stated. Add (elaborated; from `lelongPoincare` and Fubini, about 60 lines), or claim only "the first formula" in the docstring:
```lean
theorem prop41_levi {n : ℕ} {T : Cn (n + 1) → ℂ} (hT : IsDefining T) {r : ℝ} (hr : 0 < r)
    {χ : Cn (n + 1) → ℝ} (hχ : IsTest univ χ) (v : Cn (n + 1)) :
    ∫ x, (Real.log ‖T x‖ - ⨍ y in ball x r, Real.log ‖T y‖) * levi χ x v =
      Real.pi / 2 * ∫ ζ, (χ ζ - ⨍ y in ball ζ r, χ y) *
        (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T
```
* **S-2, minor (scope).** Lemma 6.10 is the only lemma of Section 6 without a named statement, here or in the README (only its inequality (8), `trace_submean`). With `lemma68` and `lemma69` it would complete the paper's route to Theorem 2. About 80 lines from `trace_submean` and `lintegral_area_le`:
```lean
theorem lemma610 (hφ : IsWeight m M φ) (hT : IsDefining T) (hW : IsUniformlyFlat ε T)
    {A : Set (Cn n)} (hAW : A ⊆ zeroSet T) (hA : IsSeparatedSet δ A) {p : ℝ≥0∞} (hp : p ≠ 0)
    (h : IsSamplingSeq φ p A) : IsSampling φ p T
```
* **S-3, minor.** `IsWeakLimit`: say in the docstring that `V = ∅` is allowed and that `V` is not required to be flat (it is, by `lemma63`, if `W` is). The convergence of hypersurfaces is defined on p. 97, that of weights on p. 98.
* **S-4, minor.** `newtonDifference`: `Γ_r` is on p. 88, not 87; say "for `n ≥ 2`" (for `n = 1` the exponent is 0 and the function vanishes).
* **S-5, minor.** `lemma67`: the docstring must say "`V` uniformly flat" and that it is deduced from `theorem2`, whose Lean proof does not use it (in the paper the order is the opposite). By N-23 the flatness is not necessary.
* **S-6, minor.** `claim_sampling`, `claim_interpolating`: say in the docstrings "uniformly separated", and "not empty" for the second one. The paper does not exclude empty sequences, and then the claim for interpolation is false (`Γ₂ = ∅`): one line in the NOTEBOOK. In `claim_sampling`, `hΓ₁`, `hΓ₂` are not necessary (D-3); keep them, they are hypotheses of Section 7.
* **S-7, minor.** `lowerDensity_not_necessary`: the docstring is right; add "for sampling" (the example says nothing about interpolation, N-35).

## Second round
Checked by reading, without compiling: the new statements, the two diffs with proofs (`Gauge.lean`, `Twisted.lean`), all docstrings of `Omitted/`, and the rewritten paragraphs of the plan. **No blockers, no majors.** All new statements are true as written:

| Statement | Edge cases | Constants and use |
|---|---|---|
| `exists_gauge_ball` | `M < 0`: the proof uses `max M 0`; `R ≤ 0`: empty ball | `C` before `φ`, `H` before `R`. Enough for A0, A2 step 1, D3 (`R = 3`) |
| `exists_weight_gauge` | `n ≥ 1`, `M < m`: no weights; `n = 0`: `M` arbitrary, so use `max M 0` in the proof; `R ≤ 0`: vacuous, `d > 0` still possible | `C, d` before `φ`, `z₀`; `H` before `R, η`. Enough for A1, C1, and for D3 directly, without smoothing in the gauge |
| `exists_modulus` | `n = 0`: `z = w`; `toReal` is harmless, the norm is finite by `MemFock` | `δ` before `φ, F`. Enough for 6.8: take `K` from `IsSampling`, then `η = 1/(2(K+1))`, then `δ` |
| `exists_weakLimit_weight`, `exists_weakLimit_defining` | `n = 0`, `W = ∅`, `V = ∅` | Enough for B2 (next line); B1 needs only `LeviTendsto` |
| `prop41_levi`, `lemma610` | `n = 0`, `W = ∅`; `A = ∅` makes the hypothesis false | |
| `exists_canonical_localized_solution`, `canonical_solution_unique` | `n = 0` | `κ, C` depend on `n, c` only; `exists_localized_solution` is unchanged |

*B2 with two subsequences*: apply the first theorem to `a` (`κ₁, ψ, H`), the second to `a ∘ κ₁` (`κ₂, S, H'`); the first conclusions pass to `κ₁ ∘ κ₂`. Only `H` enters `G_k`; of the second theorem one needs `IsDefining S`, `LeviTendsto` and the points `ω_k`, not `H'`.

Minors on Lean statements:
* **T-1.** `prop41_levi`, docstring: "`√-1∂∂̄s_r` is the current of `W` minus its average" repeats the missing factor of N-01. Say: "is `π` times (the current of `W` minus its average over balls of radius `r`) (N-01)". The formula is right.
* **T-2.** `exists_modulus`, docstring: the constant depends on `n, m, M, η` only (say it). `exists_weight_gauge`: the modulus depends also on `η`.
* **T-3.** Lines of more than 100 characters: `Newton.lean` 25, `LelongPoincare.lean` 36, `Determining.lean` 37, `WeightGauge.lean` 27, `WeakLimitFlat.lean` 25.

Minors on the plan (A2 steps 3 and 7, B1, D1, E4–E6, N1, N2 now say the right thing):
* **T-4. Lemma 6.10**: "`B(σ,δ')` … the balls are disjoint" does not fit `trace_submean`, which has radius 1. Use `B(σ,1)` and bounded overlap, `exists_card_le` (`Patching/Cover.lean`, `R = 1`). `p = ∞` is separate and trivial.
* **T-5. Lemma 6.8**: the maximal subset is `exists_separated_net` (same file).
* **T-6. D3 step 2**: the partition of unity exists, `exists_partition` with `n = 1`, `ρ = 2`: replace `ℤ[i]` by a maximal `1/4`-separated set (`exists_separated_net univ`); supports in the closed balls of radius 1, derivatives bounded; the sums `∑_m e^{-c|z-m|}` by `exists_card_le`. (`ℤ[i]` itself does not satisfy its covering condition `ρ/4 = 1/2`.)
* **T-7. D3 step 2, linearity**: one needs that sums and multiples of canonical solutions are canonical; `integrable_mul_conj` and `integrable_sq_sub` are private. Make them public or add this lemma in `Twisted.lean`.
* **T-8. B2, Montel**: `IsLocallyBoundedOn` asks for a bound for all `k`; local uniform convergence of `q_k` gives it for large `k` only, near each point. Add the finitely many continuous functions left.
* **T-9. N3**: take `ρ₁ < r` too, and any `ρ₁ < r` if `W = ∅`.
