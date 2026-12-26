# M21: results of the paper that the main proofs do not use

Notation: `|x|` Euclidean, `dx` Lebesgue measure; `levi`, `leviMass` as in `Defs.lean`; `W = {T = 0}`; `φ` a weight, `m ≤ √-1∂∂̄φ ≤ M`; `F_a = F(· + a)`. `W_a = {T_a = 0} = W - a`. Page numbers of the print.

| Part | Paper | Result | Files in `Omitted/` |
|---|---|---|---|
| A | Lemmas 6.3, 6.4: weak limits of translates | `lemma63`, `lemma64` | `WeightGauge`, `WeakLimit`, `FlatCondition`, `LogConvergence`, `WeakLimitFlat` |
| B | Lemma 6.5 (with the corrected `K*`, N-20); Lemma 6.6 (Beurling); Lemma 6.7 as a corollary | `lemma65`, `lemma66`, `lemma67` | `Determining` |
| C | Lemma 6.8; Lemma 6.9, for `0 < p ≤ ∞`; Lemma 6.10 | `lemma68`, `lemma69`, `lemma610` | `Discretize` |
| D | Claim of p. 104: sampling, `0 < p ≤ ∞`; interpolation, `1 ≤ p ≤ ∞` | `claim_sampling`, `claim_interpolating` | `ProductNorms`, `ProductSampling`; `InterpolationConstant`, `CanonicalProjection`, `CircleSum`, `Reproducing`, `ProductInterpolation` |
| E | Example of N-35 | `lowerDensity_not_necessary` | `ExampleWeight`, `ExampleSequence`, `Example` |
| N | Section 4: Newton potential, formula (3), Prop. 4.1; Lelong–Poincaré with the area of `W` | `lelongPoincare`, `prop41_levi`, `prop41` | `GraphArea`, `LelongPoincare`, `Newton` |

Definitions: `LeviTendsto u u₀`: `∫ u_k levi χ v → ∫ u₀ levi χ v` for all test functions `χ` and vectors `v`. For `u_k = log|T_k|` it is the weak convergence of the currents `Θ_{W_k}` (Lelong–Poincaré; the forms
`v ↦ levi χ v` determine all coefficients by polarization), for weights it is the definition of p. 98.
`IsWeakLimit φ T ψ S` (`(V,ψ) ∈ K*(W,φ)`, corrected): `S` defines `V`, `ψ` is a weight, and there are `a_k` with `log|T_{a_k}| → log|S|` and `φ_{a_k} → ψ` in this sense. (N-20: the hypersurface is `τ_k^{-1}(W)`.) `V = ∅` is allowed.
`IsDetermining ψ S`: `F ∈ BF^∞_ψ`, `F|V = 0` imply `F = 0`.

## A. Weak limits
**A0, global gauge.** *For `n, M, R` there is `C_R` such that every smooth `u` on `ℂⁿ` with `|levi u| ≤ M` has an entire `H` (independent of `R`) with `|u - Re H| ≤ C_R` on `B(0,R)` for all `R`.* It is the public `exists_gauge_ball` of `Gauge.lean`. For a weight `φ` apply it to `φ' = k*φ/∫k`, which is smooth, `|φ' - φ| ≤ M r₂²`.

**A1, Lemma 6.4.** *Every sequence `a_k` has a subsequence with `φ_{a_k} → ψ`, `ψ` a weight with the same `m, M`.* `q_k = φ_{a_k} - Re H_k`, `|q_k| ≤ C_R` on `B(0,R)`. Equicontinuity: `M|z|² - q_k` and `q_k` are subharmonic (in the weak sense), so
`|q_k(x) - avg_{k_r}q_k(x)| ≤ Mr²` for a cut-off of radius `r` (`abs_inv_mul_avg_sub_le`), and `avg_{k_r}q_k` is Lipschitz on `B(0,R)` with a constant `C(r,R)`. Ascoli: a subsequence converges to `ψ` uniformly on compact sets. As `∫ Re H levi χ v = 0`,
`∫φ_{a_k} levi χ v = ∫q_k levi χ v → ∫ψ levi χ v`; the bounds `m, M` pass to the limit. ∎

**A2, Lemma 6.3.** *Let `W` be uniformly flat with thickness `ε`. Every sequence `a_k` has a subsequence and an `S` with `IsDefining S`, `IsUniformlyFlat ε S` (the same `ε`), `log|T_{a_k}| → log|S|`.*
1. `T_k = T_{a_k}` is defining and `ε`-flat. `L_k = k*log|T_k|/∫k` is smooth, `0 ≤ levi L_k ≤ C` (`leviMass_log_le_of_flat`). Gauge `H_k` for `L_k`; `S_k = T_k e^{-H_k}`: same zeros, defining, `ε`-flat (the kernels of `dS_k`, `dT_k` on `W_k` agree).
2. `singularity_bounds`: `log|S_k| ≤ L_k - Re H_k ≤ C_R` on `B(0,R)`, and `log|S_k(z)| ≥ -C_{R,η}` if `dist(z,W_k) ≥ η`, `|z| < R`. Montel: a subsequence `S_k → S` uniformly on compact sets, with the derivatives.
3. `S ≢ 0`: there are `z_k ∈ B̄(0,2ε)` with `dist(z_k,W_k) ≥ ε/2`: `0`, or `w + ν` with `w ∈ W_k`, `|w| < ε/2`, `ν` normal at `w`, `|ν| = ε/2` (`norm_lt_dist_of_normal`). So `|S_k(z_k)| ≥ c`, and `|S(z_k)| ≥ c/2` for large `k`. 
4. If `S(w) = 0`, then `dist(w,W_k) → 0`: otherwise `|S_k(w)| ≥ c` along a subsequence. Conversely, limits of points of `W_k` are in `V`.
5. `dS ≠ 0` on `V`: let `w_k ∈ W_k`, `w_k → w`, `ν_k` a unit normal at `w_k`, `g_k(t) = S_k(w_k + tν_k)`. For `0 < |t| < ε`, `dist(w_k + tν_k, W_k) = |t|`, so `g_k(t)/t` has no zeros on `|t| < ε`, and `≥ c` on `|t| = ε/2`. Minimum principle:
   `|dS_k(w_k)ν_k| ≥ c`, uniformly. In the limit `|dS(w)| ≥ c`.
6. `ε`-flat: (F) is equivalent to (R): `Re⟨w₂ - w₁, ν⟩ ≤ |ν||w₂ - w₁|²/(2ε)` for `w₁, w₂ ∈ W` and `ν` normal at `w₁`. (F)⇒(R): for `|ν| < ε`, `|w₁ + ν - w₂| > |ν|` if `w₂ ≠ w₁`; square, and let `|ν| → ε`. (R)⇒(F): `w₁ + ν₁ = w₂ + ν₂`, `d = w₂ - w₁ = ν₁ - ν₂ ≠ 0`:
   `|d|² = Re⟨d,ν₁⟩ - Re⟨d,ν₂⟩ < |d|²/2 + |d|²/2`. In Lean (R) is `|dT(w₁)(w₂-w₁)| ≤ |dT(w₁)||w₂-w₁|²/(2ε)`. (R) passes to the limit: normals at `w` are the multiples of the gradient, `dS_k(w_k) → dS(w) ≠ 0`.
7. *If entire `f_k → F ≢ 0` locally uniformly, then `∫log|f_k|g → ∫log|F|g` for continuous `g` with compact support* (`tendsto_integral_log_norm_mul`; no flatness, no charts). `log|f_k|` is subharmonic and locally bounded above, uniformly in `k`: compare it with its averages over small balls (sub-mean value
   property, Fubini) and use dominated convergence where `F ≠ 0`. So `∫log|T_k|levi χ v = ∫log|S_k|levi χ v → ∫log|S|levi χ v`. ∎
A1 and A2 give more, and B uses it: `q_k → ψ` and `S_k → S` uniformly on compact sets.

## B. Lemmas 6.5, 6.6, 6.7
**B1, Lemma 6.5.** *If `(V,ψ) ∈ K*(W,φ)`, then `D⁻_ψ(V) ≥ D⁻_φ(W)`.* Let `0 < α' < D⁻_φ(W)`; there is `r₀` with `D(W,z,r) > α'` for all `z` and `r ≥ r₀`. Fix `z`, `r'' < r < r'`, `r ≥ r₀`. For each `k` there is a unit `v_k` with
`α' leviMass φ_{a_k} z r v_k ≤ leviMass log|T_{a_k}| z r v_k` (`leviMass u z r (cv) = |c|² leviMass u z r v`; translation). Pass to `v_k → v`. With cut-offs `k'` (1 on `B(0,r)`, support in `B(0,r')`) and `k''` (1 on `B(0,r'')`, support in `B(0,r)`):
`α' ∫φ_{a_k}levi(k''(·-z))v_k ≤ ∫log|T_{a_k}|levi(k'(·-z))v_k`. Both sides are real quadratic forms in `v_k` whose coefficients converge (polarization in a basis), so they converge along `v_k → v`. Limit: `α' leviMass ψ z r'' v ≤ leviMass log|S| z r' v` (`leviMass_log_le`, `ofReal_levi_avg_log_le`).
As `ψ` is a weight, `leviMass ψ z r' v ≤ (1 + (M/m)((r'/r'')^{2n} - 1)) leviMass ψ z r'' v`. So `D(V,z,r') ≥ α'/(1+η)` for all `z` and all `r' > r₀`, `η` as small as we want. ∎

**B2, Lemma 6.6.** *`W` uniformly flat; if all pairs of `K*(W,φ)` are determining, `W` is sampling for `BF^∞_φ`.* `traceNorm ≤ fockNorm` is trivial. If the other inequality fails for every constant there are `F_k`, `sup|F_k|e^{-φ} = 1`, `sup_W|F_k|e^{-φ} ≤ 1/k`. Take `a_k` with
`|F_k(a_k)|e^{-φ(a_k)} ≥ 1/2`, and subsequences as in A1, A2. `G_k = (F_k)_{a_k}e^{-H_k}`: `|G_k| ≤ e^{q_k}`, `|G_k(0)| ≥ e^{q_k(0)}/2`. Montel: `G_k → G`, `|G| ≤ e^ψ`, `G(0) ≠ 0`. If `w ∈ V` there are `w_k ∈ W_k`, `w_k → w`, and `|G_k(w_k)| ≤ e^{q_k(w_k)}/k → 0`, so `G(w) = 0`.
So `(V,ψ) ∈ K*` is not determining. ∎ (`n = 0`: `W = ∅`, `S` constant, `1 ∈ BF^∞`; the proof covers it.)

**B3, Lemma 6.7.** *`V` uniformly flat, `D⁻_ψ(V) > 1` ⇒ determining*: by `theorem2`, `p = ∞`, `F = 0` on `V` gives `‖F‖ ≤ C·0`. (The proof in the paper is not valid, N-23.)

## C. Lemmas 6.8, 6.9
`Σ ⊂ ℂⁿ` is separated: `|σ - σ'| ≥ δ > 0` for `σ ≠ σ'`.
**C1.** *There is a modulus `η(δ) → 0`, depending on `n, m, M`, with `| |F(z)|e^{-φ(z)} - |F(w)|e^{-φ(w)} | ≤ η(|z-w|)‖F‖_∞` for `|z-w| ≤ 1`.* By translation `z = 0`; with the gauge, `|F|e^{-φ} = |Fe^{-H}|e^{-q}`, `|Fe^{-H}| ≤ C‖F‖` on `B(0,2)`, so it is Lipschitz on `B(0,1)`, and `q` is bounded and
equicontinuous (A1).
**Lemma 6.8.** `Σ` a maximal `δ`-separated subset of `W` (`exists_separated_net`, `Patching/Cover.lean`). For `w ∈ W` there is `σ` with `|w-σ| < δ`, so `sup_W ≤ sup_Σ + η(δ)‖F‖ ≤ sup_Σ + η(δ)K sup_W`; take `η(δ)K ≤ 1/2`. ∎
**Lemma 6.9** *`0 < p ≤ ∞`, `Σ` separated and sampling for `BF^∞_{φ+ε|z|²}` ⇒ sampling for `BF^p_φ`.* No duality: let `g ∈ BF^p_φ`; `g ∈ BF^∞_φ` (`fockNorm_top_lt_top`, after replacing `φ` by the smooth `φ' = k*φ/∫k`, `fockNorm_le_of_abs_sub_le`). For `z ∈ ℂⁿ`, `f(w) = g(w)e^{2ε⟨w,z⟩-ε|z|²}` has `|f(w)|e^{-φ(w)-ε|w|²} = |g(w)|e^{-φ(w)}e^{-ε|w-z|²}`. So
`|g(z)|e^{-φ(z)} ≤ K sup_σ|g(σ)|e^{-φ(σ)}e^{-ε|z-σ|²}`. For `p < ∞` bound the `p`-th power of the supremum by the sum and integrate in `z`. The other inequality is the sub-mean value property on the disjoint balls `B(σ,δ/2)`. ∎

**Lemma 6.10** *`W` uniformly flat, `Σ ⊂ W` separated and sampling for `BF^p_φ` ⇒ `W` is sampling.* `|F(σ)|^pe^{-pφ(σ)} ≤ C∫_{W∩B(σ,1)}|F|^pe^{-pφ}dA` (`trace_submean`), and the balls have bounded overlap (`exists_card_le`, `Patching/Cover.lean`); `p = ∞` is trivial; the other inequality is `lintegral_area_le`. ∎

## D. The Claim of p. 104
`φ(z,w) = φ₁(z) + φ₂(w)`, `φ_j` weights on `ℂ`; `Γ₁, Γ₂ ⊂ ℂ`, `Γ₁` separated; for interpolation both not empty (if `Γ₂ = ∅` the product is empty, so interpolating, and nothing follows for `Γ₁`). The paper recovers the Claim from the density theorems in one variable. The necessity part of them is not needed.
**D1, sampling.** (⇐) `p = ∞`: `|F(z,w)|e^{-φ} ≤ K₁sup_γ|F(γ,w)|e^{-φ₁(γ)-φ₂(w)} ≤ K₁K₂ sup_{γ,λ}`. `p < ∞`: by Tonelli almost every slice `F(·,w)` is in `BF^p_{φ₁}`, and `∑_γ∫dw|F(γ,w)|^p… ≤ K₁^p‖F‖^p < ∞`, so every slice `F(γ,·)`, `γ ∈ Γ₁`, is in `BF^p_{φ₂}`: this gives both inequalities. (`Γ₁` is countable, as it is separated; nothing is needed for `Γ₂`.)
(⇒) `F = f⊗g`, `‖F‖ = ‖f‖‖g‖` on `ℂ²` and on `Γ₁×Γ₂`. Take `g ≠ 0` in `BF^p_{φ₂}` (it exists for all `p`: `exists_extension` at one large scale for the point `T(x) = x 0`; density at scale `r` at most `(π/2)/(mπr²)` by `leviMass_log_line`, `count ≤ 1`). With `f₀, g₀ ≠ 0` the first inequality gives `‖f₀‖_{Γ₁}, ‖g₀‖_{Γ₂} ≠ 0`, the second one that they are finite; fix one factor. ∎
**D2, interpolation (⇒)**, `1 ≤ p ≤ ∞`. `λ₀ ∈ Γ₂`, `a ∈ ℓ^p(Γ₁)`: interpolate `a⊗δ_{λ₀}` by `F`; `f = F(·,λ₀) ∈ BF^p_{φ₁}`. ∎
**D3, interpolation (⇐)**, `1 ≤ p ≤ ∞`.
1. *Constants.* `Γ_j` interpolating ⇒ there is `C_j` such that `F` can be chosen with `‖F‖ ≤ C_j‖a‖` (`exists_interpolation_constant`; the proof of the open mapping theorem, Baire and iteration, directly on absolutely convergent series in `BF^p`).
2. *Discrete reproducing formula in `ℂ`.* *For `η > 0` there are points `ζ_i` (countably many, finite unions of separated sequences) and entire `e_i` with `|e_i(z)|e^{φ₁(ζ_i)-φ₁(z)} ≤ Ce^{-c|z-ζ_i|}`, and for `F ∈ BF^∞_{φ₁}`, `E = F - ∑F(ζ_i)e_i` satisfies
   `|E(z)|e^{-φ₁(z)} ≤ η∑_{m∈Λ}e^{-c|z-m|}sup_{B(m,3)}|F|e^{-φ₁}`.* Let `m` run through a maximal 1/4-separated set `Λ`, and `χ_m` be a smooth partition of unity, `χ_m` supported in `B(m,1)` (`exists_partition`); `H_m` a gauge of a smooth weight near `φ₁` on `B(m,3)`; `Pg = g - u`, `u` the canonical solution of `∂̄u = ∂̄g` in `L²(e^{-2φ₁'})`, `φ₁'` smooth near `φ₁` (`exists_canonical_localized_solution` with `c = 2m`; `integrable_mul_conj`, `integrable_sq_sub`; linear by `canonical_solution_unique`; pointwise bounds by `sq_weighted_mul_integral_le`). Index the points by `(m,l)`: they may coincide for different `m`.
   Cauchy's formula on `|ζ-m| = 2` and its Riemann sum with `N` points `ζ_{m,l} = m + 2e^{2πil/N}`: `A_mF(z) = ∑_l N^{-1}(1 - (z-m)/(ζ_{m,l}-m))^{-1}e^{H_m(z)-H_m(ζ_{m,l})}F(ζ_{m,l})`, `|F - A_mF|e^{-φ₁} ≤ (C/N)sup_{B(m,3)}|F|e^{-φ₁}` on `B(m,1)`.
   Put `e_{m,l} = P(χ_m N^{-1}(…)^{-1}e^{H_m-H_m(ζ_{m,l})})`. If `g` is smooth with support in `B(m,1)` and `|g|, |∂̄g| ≤ Ae^{φ₁}`, then `g - Pg` is the canonical solution of `∂̄u = ∂̄g`, and the localized estimate (`Twisted.lean`) gives `|Pg(z)|e^{-φ₁(z)} ≤ CAe^{-c|z-m|}`. This gives the bound of `e_{m,l}`, and, for
   `D_m = χ_m(F - A_mF)`, `|D_m|, |∂̄D_m| ≤ (C/N)e^{φ₁}sup_{B(m,3)}|F|e^{-φ₁}`, the bound of `∑PD_m`. Finally `F = lim_R P(∑_{|m|≤R}χ_mF)` pointwise: `X_R = ∑_{|m|≤R}χ_m`, `u_R = X_RF - P(X_RF)` is canonical for `F∂̄X_R`; the localized estimate with centre `z` gives `|u_R(z)|²e^{-2φ₁} ≤ C∫_{||ζ|-R|<2}e^{-c|ζ-z|}dζ → 0` (`u_R` is holomorphic near `z` for large `R`). By linearity of `P`, `F - ∑_{m,l}F(ζ_{m,l})e_{m,l} = ∑_mPD_m`. ∎
   *Form used in Lean* (`exists_reproducing`): `|E(z)|e^{-φ₁(z)} ≤ η∫e^{-c|z-x|}|F(x)|e^{-φ₁(x)}dx`, from the above by the sub-mean value property (`sup_{B(m,3)}|F|e^{-φ₁} ≤ C∫_{B(m,4)}|F|e^{-φ₁}`, `e^{-c|z-m|} ≤ e^{4c}e^{-c|z-x|}`, bounded overlap); `c` does not depend on `η`.
3. *One step.* Let `‖a‖_{ℓ^p(Γ₁×Γ₂)} = 1`. For `λ ∈ Γ₂` let `F_λ ∈ BF^p_{φ₁}`, `F_λ(γ) = a(γ,λ)`, `‖F_λ‖ ≤ C₁‖a(·,λ)‖`. For each `i` let `G_i ∈ BF^p_{φ₂}`, `G_i(λ) = F_λ(ζ_i)e^{-φ₁(ζ_i)}`, `‖G_i‖ ≤ C₂‖(F_λ(ζ_i)e^{-φ₁(ζ_i)})_λ‖`; `∑_i‖G_i‖^p ≤ C∑_λ‖F_λ‖^pe^{-pφ₂(λ)} ≤ C`.
   `G(z,w) = ∑_ie^{φ₁(ζ_i)}e_i(z)G_i(w)` is entire and `‖G‖_p ≤ C` (Hölder with the kernel `e^{-c|z-ζ_i|}`). For `λ ∈ Γ₂`, `G(·,λ) = ∑_iF_λ(ζ_i)e_i`, so `a(γ,λ) - G(γ,λ) = E_λ(γ)`, and by 2 its norm in `ℓ^p(Γ₁×Γ₂)` is `≤ Cη`. Here no linear or measurable choice of the `G_i` is needed.
4. `Cη ≤ 1/2` (this `C` does not depend on `N`), iterate, and add the series (it converges in `BF^p_φ`, so uniformly on compact sets). ∎
For `0 < p < 1` the spaces are not normed; the paper has `1 ≤ p ≤ ∞`, and nothing is claimed.

## E. The example of N-35
*In `ℂ²` there are a smooth weight `φ` and a uniformly flat `W` that is sampling for all `0 < p ≤ ∞`, with `D⁻_φ(W) < 1`.*
1. *Weight* (`exists_example_weight`). `P(z,w) = 2χ(|z|²)Re(z²e^{i Re w})`, `χ` smooth, `1` on `(-∞,9/4]`, `0` on `[4,∞)`. `φ = |z|² + |w|² + δ∑_{k≥0}R_k²P((z-a_k)/R_k, w/R_k)`, `R_k = 2^kR`, `a_k = 8R_k`; the discs `|z-a_k| ≤ 2R_k` are disjoint. The second derivatives of `P` are bounded, so for small `δ`
   `φ` is a weight with `m = 1/2`, `M = 3/2`, for every `R > 0`.
2. With `z_k = (z-a_k)/R_k` and `|z_k| < 3/2`: `𝓛P_{zz̄} = 0`, `|𝓛P_{zw̄}| = |z_k|`, `|𝓛P_{ww̄}| ≤ |z_k|²/2`. So there are test vectors `v = (1,t)` with `levi φ v ≤ 1`, and `≤ 1-κ`, `κ = δ²/8`, if also `|z_k| ≥ 1/2`; everywhere there is one with `levi φ v ≤ 3/2` (`t = 0`). By `levi_schur`, `det H ≤ levi φ v·H_{ww}`.
3. *Mean.* Over the ball `B((a_k,0),R_k)` the mean of `√-1∂∂̄φ` is `I`: substitute `z → iz` in the unit ball (`z e^{i Re w}` and `z²e^{i Re w}` change sign under `z → -z`, resp. `z → iz`). So `leviMass φ (a_k,0) R_k v = |v|²Vol`.
4. *Sequence* (`exists_example_points`). `N ≥ 1/κ`. In place of the exact minimum of the Levi form take a step function `ν` with room at the jumps: `ν = N-1` if `3/4 ≤ |z_k| ≤ 5/4` for some `k`, `ν = N` if `|z_k| < 3/4`, `ν = 2N` elsewhere. `Γ`: at each point `γ` of the lattice `sℤ[i]` the `ν(γ)` points `γ + sj/(2N)`, with
   `2(1+c)s² = πN`. `Γ` is separated with constant `s/(2N)`, and `n·π(r-2s)² ≤ s²#(Γ∩D(z,r)) ≤ n'·π(r+2s)²` if `n ≤ ν ≤ n'` on the lattice points near the disc. `T(z,w) = σ(z)`, `σ` entire with simple zeros at `Γ`.
5. *Sampling*, for all `p`, by `exists_isDominating_lines` and `sampling_of_isDominating`: it is enough that `(1+c/2)det H ≤ #(Γ∩D(z,r))/(2r²)·H_{ww}`. If `r < R/4`, then `N·det H(z,w) ≤ ν(γ)H_{ww}(z,w)` for `|γ-z| < r`, by 2 and the room at the jumps (`N(1-κ) ≤ N-1`), and
   the lower count gives the inequality for `r ≥ r(c,s)`.
6. *Density.* `tsum_sections_le` bounds the areas of the sections of `B(x,ρ)` by `(πr²)⁻¹∫_{B(x,ρ+r)}#(Γ∩D(·,r))`. In `B((a_k,0),R_k)` the upper count has `ν ≤ N`, and `ν = N-1` on the ball of radius `R_k/16` with centre `(a_k+7R_k/8, 0)`; its share of the volume is `16^{-4}`. So `D(W,(a_k,0),R_k) ≤ 1-η/4`,
   `η = 1/(65536N)`, `c = η/4`, and `D⁻ < 1` as `R_k → ∞`. Order of the choices: `δ, κ; N; c; s; r; R`. ∎
Checked numerically before the proof: the closed forms, 2 and 3.

## N. The Newton potential, `n ≥ 2`
`dA` is the area on `W`: `μHE[2n-2]` of Mathlib (Hausdorff measure with the Euclidean normalization), restricted to `W`. `W` is any smooth hypersurface.
**N1, area of a graph.** *`γ` holomorphic on an open `U ⊂ ℂᵐ`, `g(x) = (x,γ(x))`: `∫_{g(U)}f dA = ∫_U f(g(x))(1+|∂γ|²)dx`.* It is TauCeti's `integral_image_eq_integral_normDet_fderiv_smul` (`MeasureTheory/Function/AreaFormula/Integral`); only `normDet(x ↦ (x,ax)) = 1+|a|²` is left, for a complex linear `a : ℂᵐ → ℂ` seen as real.
**N2, Lelong–Poincaré** (`lelongPoincare`). *`∫log|T|levi χ v = (π/2)∫_Wχ(ζ)|⟨v,ν(ζ)⟩|²dA(ζ)`, `ν` the unit normal, `|⟨v,ν⟩| = |dT(v)|/|dT|`.* `W` need not be flat: the charts come from `exists_implicit` (`Flat.lean`), and give that the area is locally finite. Partition of unity: off `W`, `log|T|` is pluriharmonic and both sides are 0.
Near `w₀ ∈ W`: both sides are quadratic forms `Q(v)` with the parallelogram law. `ν₀` normal at `w₀`, `η > 0` small: `ν₀, ν₀ ± ηv` are transversal to `W` at `w₀` and `2η²Q(v) = Q(ν₀+ηv) + Q(ν₀-ηv) - 2Q(ν₀)`. For a transversal `u` take unitary coordinates `(x,y)` with `y` along `u` (not the normal): near `w₀`, `W` is `y = γ(x)`, only
`∂_y∂̄_yχ` appears, and Fubini with the formula in one variable gives `(π/2)|u|²∫χ(x,γ(x))dx`; by N1 this is the right side, as `|⟨u,ν⟩|²(1+|γ'|²) = |u|²`. Take `χ` supported in the intersection of the three charts. ∎
*Second formula of Prop. 4.1* (`prop41_levi`): `∫avg_{B(x,r)}log|T| levi χ x v dx = ∫log|T| levi(avg_{B(·,r)}χ) v` by Fubini; `lelongPoincare` for the two test functions. (The average of `χ` on balls is smooth with compact support.)
**N3, (3) and the first formula of Proposition 4.1** (`prop41`). In Lebesgue measure `G(z,ζ)ω^{n-1}|_W` with `c(n) = 1/(πⁿ2ⁿ(n-1))` and `√-1∂∂̄log|T| = π[W]` give the factor `π(n-1)!2^{n-1}c(n) = b_n = (n-2)!/(2π^{n-1})`. *For `z ∉ W`:*
`b_n∫_{W∩B(z,r)}(-|z-ζ|^{2-2n} + avg_{x∈B(z,r)}|ζ-x|^{2-2n})dA(ζ) = log|T(z)| - avg_{B(z,r)}log|T|`, *the integrand is `≤ 0` for `ζ ≠ z` and integrable.* For a smooth radial probability density `h` on `B(0,ρ)` let `U_h = |·|^{2-2n}*h`: smooth, equal to `|·|^{2-2n}` for `|x| ≥ ρ`. `h₁` on `B(0,ρ₁)`, `ρ₁ < min(r, dist(z,W))`, `h₂` on `B(0,r)`:
`χ = U_{h₁} - U_{h₂}` is a test function on `B(0,r)`, `Δχ = -(2n-2)σ_{2n-1}(h₁-h₂)`, `σ_{2n-1} = 2πⁿ/(n-1)!`. By N2 (trace: `∑_j levi χ e_j = Δχ/4`, `∑_j|⟨e_j,ν⟩|² = 1`): `(π/2)∫_Wχ(·-z)dA = -(πⁿ/(n-2)!)(h₁*log|T| - h₂*log|T|)(z)`. Here `h₁*log|T|(z) = log|T(z)|` exactly (mean value), and `U_{h₁} = |·|^{2-2n}` on `W - z`:
no limit in `h₁`. Let `h₂ → 1_{B(0,r)}/V`, with `U_{h₂}` bounded near `W ∩ B̄(z,r)` (dominated convergence, finite area). ∎ The kernel is in TauCeti for `EuclideanSpace ℝ (Fin d)` (`Analysis/PDE/FundamentalSolution/Euclidean`: `contDiff_newtonianKernel_convolution`, `laplacian_newtonianKernel_convolution`,
`setIntegral_ball_newtonianKernel_sub_lt`, `setIntegral_ball_newtonianKernel_sub_of_le_norm_sub`); transfer by a linear isometry `ℂⁿ ≃ ℝ²ⁿ`. Checked numerically for `n = 2, 3, 4`.
