# Notebook

Mistakes, gaps, wrong constants, clarifications and possible simplifications found in

> J. Ortega-Cerdà, A. Schuster, D. Varolin, *Interpolation and sampling hypersurfaces for the Bargmann-Fock space in higher dimensions*, Math. Ann. **335** (2006), 79–107 (MR2217685)

while formalizing it. Pages are those of the printed article. **E** false statement, **P** wrong step in a proof of a true statement, **G** gap, **K** wrong constant, **T** misprint,
**C** clarification, **S** simplification. The column "Lean" names the statement (namespace `FH`) that covers the entry; all of them are proved. All corrections are in `fixed/hypersurfaces_fixed.pdf`, except N-17, N-33 and N-36, which are only recorded here.

**Main results.** Theorem 1 (for `1 ≤ p < 2` still modulo the estimate for `∂̄` that the paper assumes, N-17) and Theorem 2 stand; their proofs need repairs (N-12 to N-16, N-20 to N-23, N-26). Theorems 3 and 4 are false as printed and true with uniform hypotheses and the right constant (N-27 to N-31); for `1 ≤ p < 2` Theorem 3 is conditional like Theorem 1.

| Entry | Page | Kind | Subject | Lean |
|---|---|---|---|---|
| N-01 | 80, 88, 98–99 | K | `Υ_W` is `π` times the average of `Θ_W` | `lelongPoincare`, `prop41_levi`; `integral_log_norm_mul_levi_one`, `_two` (lines) |
| N-02 | 80 | C | Measures in the averages; `M` depends on `φ` | `leviMass`, `density` |
| N-03 | 81 | T, C | Average number of intersections; `v` depends on `z` and `r` | – |
| N-04 | 83 | C | What condition (F) means | `IsUniformlyFlat` |
| N-05 | 83–84 | G | Proof of Proposition 3.1 | `norm_lt_dist_of_normal`, `infDist_lt_iff` |
| N-06 | 84–85 | P | Proof of Proposition 3.2(A) | `exists_graph` |
| N-07 | 85–87 | K, T, G | Proof of Proposition 3.2(B) | `area_ball_le` |
| N-08 | 87 | E | Graphs of polynomials are not always uniformly flat | – |
| N-09 | 87 | C | Section 4: smoothing for sampling; the kernel for `n = 1` | `prop41` (`n ≥ 2`) |
| N-10 | 89 | K | `1/(4V(r))` should be `1/(4nV(r))` | `prop41` (the result; other proof) |
| N-11 | 89–90 | G, S | Proof of Lemma 4.2(b) | `singularity_bounds` |
| N-12 | 91–92 | G, T | Radii in Proposition 5.1 | `exists_local_extension` |
| N-13 | 92, 94 | P | The cover, and the slicing in Lemma 5.3 | `exists_patching` |
| N-14 | 95 | P | `h` is zero on `W`, not near `W`: the case `p > 2` | `exists_extension` |
| N-15 | 95 | G | Berndtsson's theorem and the singular weight `ξ` | `exists_localized_solution`, `exists_extension` |
| N-16 | 95–96 | P | The same as N-14 for `p < 2` | `exists_extension` |
| N-17 | 81, 96 | C | The range `1 ≤ p < 2` in Theorem 1 | `theorem1` |
| N-18 | 96, 104 | C | On what the constant in Theorem 1 depends | `exists_extension` |
| N-19 | 96–97 | C, T | Beginning of Section 6 and Proposition 6.1 | `lintegral_area_le` |
| N-20 | 98–99 | E | `τ_n(W)` is paired with `φ∘τ_n` | `IsWeakLimit`, `lemma65` (corrected) |
| N-21 | 98–99 | G | Quantifiers in the proof of Lemma 6.5 | `lemma65` |
| N-22 | 98 | G, T | Lemmas 6.3 and 6.4 | `lemma63`, `lemma64` |
| N-23 | 99–100 | P | The proof of Lemma 6.7 | `norm_le_of_isDominating`; `lemma67` (uniformly flat `V`) |
| N-24 | 99–100 | K | The critical value in (6) is `2/π` | `lineMass`, `theorem3` |
| N-25 | 101 | P, T | "`R` is onto" | `lemma69` |
| N-26 | 102 | K, T | The choice of `ε` at the end of the proof of Theorem 2 | `theorem2` |
| N-27 | 104 | K | The constant in (9) and in the formula for `D(W,x,r)` | `theorem3` |
| N-28 | 105 | E | Theorem 4 is false with the constant of (10) | `theorem4_printed_constant_false`, `theorem4` |
| N-29 | 104–105 | E | Theorems 3 and 4 need uniform hypotheses | `theorem3`, `theorem4` |
| N-30 | 104 | G | From (9) to `D⁺(W) < 1` | `theorem3` |
| N-31 | 105 | G | From (10) to "`W` is sampling" | `sampling_of_isDominating`, `theorem4` |
| N-32 | 105 | E | The example after Theorem 3 satisfies (9) | – |
| N-33 | 97–102 | S | Theorem 2 without weak limits | `fockNorm_top_le`, `exists_sampling_constant`, `theorem2` |
| N-34 | passim | T | Slips and references | – |
| N-35 | 82 | E | "Plausible" that the condition of Theorem 2 is necessary | `lowerDensity_not_necessary` |
| N-36 | 104 | C, S | The Claim on products: empty sequences; no necessary conditions are needed | `claim_sampling`, `claim_interpolating` |

Notation: `ω = √-1∂∂̄|z|²`, so `ωⁿ = n! 2ⁿ dV`; the form `√-1∑ a_{jk} dz_j∧dz̄_k` evaluated at `(v,v)` is `∑ a_{jk} v_j v̄_k`.

## N-01 (K). The factor `π` (pp. 80, 88, 98–99)
Printed: `Υ_W = Θ_W * 1_B/Vol(B)`; "the trace of `Υ_W(z,r)` is precisely the average area"; `√-1∂∂̄s_r = Θ_W - Θ_W * 1_B/Vol(B)` (Prop. 4.1); `∫Θ_W(v,v) ≥ (1-ε)α∫√-1∂∂̄φ(v,v)` (Lemma 6.5).
Since `√-1∂∂̄log|T| = πΘ_W` (Lelong–Poincaré; used correctly in (3)), `Θ_W` must be replaced by `πΘ_W` in all these places. For Lebesgue area and volume the trace is `(π/2)·Area/Vol`, because `Θ_W∧ω^{n-1}` is `(n-1)!2^{n-1}` times the area, and `α∧ω^{n-1} = (tr α/n) ωⁿ`.
The definitions of `Υ_W` and `D` are right: for `n = 1`, `φ = |z|²`, `D = 1` is the density `2/π`, the critical one.

## N-02 (C). Measures (p. 80)
In `Υ_W` and `φ_r`, `Vol` and the convolution must refer to the same measure as the integrals, `ωⁿ`. The constant `M` in the definition of sampling depends also on `φ`.

## N-03 (T, C). Geometric interpretation (p. 81)
"(which may depend on the point `p`)": the point is `z` (`p` is the exponent), and `v` depends also on `r`; this matters in N-23. `Υ_W(z,r)(v,v)` is the average number of intersections with the lines parallel to `v` only up to a factor that depends on `n` and `r`.

## N-04 (C). Condition (F) (p. 83)
"`N_{ε₀}(W)` is diffeomorphic to a neighbourhood of the zero section in the normal bundle" is too weak if read literally. What is meant and used: the map `(z,ν) ↦ z+ν`, `ν ⊥ T_{W,z}`, `|ν| < ε₀`, is a diffeomorphism onto `N_{ε₀}(W)`.
The unique nearest point, printed as an extra condition on `∂N_{ε₀}(W)`, then follows for all points of `N_{ε₀}(W)`: if `p = z+ν` and `z'` is a nearest point then `p = z'+ν'` with `ν'` normal, `|ν'| ≤ |ν| < ε₀`, and injectivity gives `z' = z`.
Consequence, used several times: for `p, q ∈ W` and `u` normal to `W` at `p`,

(R) `2ε₀ Re⟨q-p,u⟩ ≤ |u| |q-p|²`

(for `|u| < ε₀`, `|q-p-u| ≥ |u|`; let `|u| → ε₀`). From (R): the nearest-point map is Lipschitz on `N_ε(W)` with constant `ε₀/(ε₀-ε)`. Conversely (R) for all `p, q` implies (F) for closed `W`: it gives injectivity and the nearest point, and `‖H‖ ≤ 1/ε₀` (N-07), so the Jacobian of `(z,ν) ↦ z+ν` does not vanish.

## N-05 (G). Proposition 3.1 (pp. 83–84)
The proof takes points of `∂N_{ε₀}(W)` only, although the claim is about `N_ε(W)`, `ε ≤ ε₀`; "the points `z₀+e^{iθ}(p₀-z₀)` all minimize the distance" does not follow from orthogonality; and "it is now clear that the map is a diffeomorphism" is the hypothesis.
"For `ε₀` sufficiently small" should be "for `ε₀` as in (F)". "The vector `conj(dT(z))` is orthogonal to `T_{W,z₀}`": read `dT(z₀)`. Proof: `W` is closed, so `p ∈ N_ε(W)` has a nearest point `z₀`; `p - z₀` is orthogonal to `T_{W,z₀}`, hence a multiple of `conj(dT(z₀))`; (F) gives the rest.

## N-06 (P). Proposition 3.2(A) (pp. 84–85)
Printed: the line through the "entry and exit points" of `W̃` is vertical and can be translated until it is tangent to `W̃`; the normal at that point "must meet the disk `{0}×D`". The first step is no argument in real codimension 2 (nothing makes the line vertical, and a translated secant need not become tangent). The second one is false for
`n ≥ 3`: the normal line at `(x,y)` is `{(x+ζν,y)}`, `ν ∈ ℂ^{n-1}`, and meets `{0}×ℂ` only if `x` is parallel to `ν`. The statement is true.
Proof. By N-04 the points of `W` with `|x|, |y| < ε₀` satisfy `|y| ≤ h(x) = ε₀ - √(ε₀²-|x|²) < ε₀`. So the number of zeros of `T(x,·)` in `|y| < ε₀` is locally constant in `x` (argument principle on a circle `h(x) < |y| = ρ < ε₀`), hence constant on `|x| < ε₀`. For `x = 0` the only zero is `y = 0`, and it is simple. So
for each `x` there is exactly one zero, a simple one, and it depends holomorphically on `x`. The better bound `|f| ≤ h` is used in N-07.
In the statement, `f(w+x)`, `T_{W,w}∩B(w,ε)` and the product in the definition of `D_W(w,ε)` mix two origins; read `W∩D_W(w,ε₀) = {w+x+f(x)n_w}`, `|f(x)| ≤ |x|²/ε₀`.

## N-07 (K, T, G). Proposition 3.2(B) (pp. 85–87)
* `dV = (√-1)ⁿ/(n!2ⁿ) dx₁∧…`: the `n!` is wrong; it belongs to `ωⁿ = n!2ⁿdV`.
* The `t`-integral runs over `|t| < αε₀/|(-conj(df(x)),1)|`, as in the definition of `S_δ(ε₀)`, not over `|t| < αε₀`.
* `Φ*dx̄_i` is the conjugate of `Φ*dx_i`, so its first term is `-t̄ ∑ f_{ij}dx_j`; printed `-t`. The same in the third row of both matrices on p. 86. With `t` the determinant is not real.
* `|f_{ij}(0)|² ≤ 9/ε₀²` is true, but the difference quotient given as its source yields only `4/ε₀` (`i ≠ j`) and `6/ε₀` (`i = j`), i.e. squares 16 and 36. Better: `|xᵗHx| = lim 2|f(sx)|/s² ≤ |x|²/ε₀` for `H = (f_{ij}(0))`, by `|f| ≤ h`, and by polarization `‖H‖ ≤ 1/ε₀`. Then
  `J(0,t) = det(I - |t|²HH*)` lies between `(1-|t|²/ε₀²)^{n-1}` and `1`: the Jacobian of the normal map, needed also in N-13 and N-19.
* `Vol(N_{αε₀}(W)∩B(z,R)) ≥ Cε₀²Area(W∩B(z,R))` does not follow, because the slabs over `W∩B(z,R)` lie only in `B(z,R+αε₀)`. Put this ball in the middle term; the conclusion is the same.

## N-08 (E). Graphs of polynomials (p. 87, Remark)
Printed: "the graph of any polynomial in `(n-1)`-variables is a uniformly flat hypersurface". False for `n ≥ 3`: for `y = x₁²x₂` the tangent space at `p = (0,k,0)` is `{y=0}`, `q = (s,k,ks²)` is on the graph, and (R) gives `2ε₀k ≤ 1 + k²s²`; `s → 0` and `k → ∞` give a contradiction.
True: degree at most 2, or `n = 2`. It is enough to check (R). Degree 2: `|Q(x+h)-Q(x)-dQ(x)h| ≤ C|h|²`. One variable, degree `d ≥ 2`: if `|h| ≤ 1+|x|`, the distance from `q` to the tangent line at `p` is at most `C|h|²(1+|x|)^{d-2}/√(1+|P'(x)|²) ≤ C'|h|²`; if `|h| ≥ 1+|x|` it is at most `|q-p| ≤ |q-p|²`.

## N-09 (C). Section 4 (p. 87)
"For the sampling problem, one must smooth out this weight near `W`": this is not done in the paper; delete. `c(n) = 1/(πⁿ2ⁿ(n-1))` is right for `n ≥ 2`; for `n = 1` the kernel is `G = π⁻¹log|z-ζ|`. The proofs of Theorems 1–4 do not use `G`; `prop41` treats `n ≥ 2`.

## N-10 (K). Proposition 4.1 (p. 89)
`√-1∂∂̄u∧ω^{n-1} = (1/4n)Δu ωⁿ`, so `1/(4V(r))` should be `1/(4nV(r))`, twice.

## N-11 (G, S). Lemma 4.2(b) (pp. 89–90)
The estimate of `I_r` is not needed: for `n ≥ 2`, `G ≤ 0`, so the second term of (3) is non-negative and `s_r(z) ≥ π∫_{W∩B(z,r)}G ω^{n-1} ≥ -πc(n)ε^{2-2n}∫_{W∩B(z,r)}ω^{n-1}`. What is needed, and not said, is the area bound of Proposition 3.2(B). For `n = 1`, `Γ_r(z,ζ) ≥ π⁻¹log(ε/2r)`. (In the superfluous part, `ρ = r-|ζ|` should be
`r-|z-ζ|`, and `I_r` is defined over `B(z,r+1)` but split over `B(z,r)`.)

## N-12 (G, T). Proposition 5.1 (pp. 91–92)
It extends `f` to `B(w,ε)`, but p. 92 uses the extension on `B(w_i,3ε/2)`. The proof gives this: `|g(x)| ≤ |x|²/(2ε)`, so for `|x| < 3ε/2` the point `(x,g(x))` has norm `< (15/8)ε < 2ε`, and `B(w,3ε/2) ⊂ Q_ε`.
Slips: `g(x-z')` → `g(z'-w')`; `g` is defined on `|x| < 2ε`, not on `ℂ^{n-1}`; "For any `0 < p ≤ ∞`" repeats the hypothesis; "should replaced"; on p. 92 the proposition is called a lemma. In Lemma 5.2 only the bound for `|Δφ|` is used.

## N-13 (P). The cover, and Lemma 5.3 (pp. 92, 94)
Printed: `∫_{B_i∩B_j}|G_ij|^p e^{-p(φ+s_r)} ≲ ∫_{(B_i∩B_j)∖N_{ε/2}(W)}…`, because "`B_ij ≃ U×D(0,ε)`". False for intersections of balls. Let `W = {y=0}` and `2√2 ε ≤ |w_i-w_j| < 3ε`, which the cover allows. A point of `B(w_i,3ε/2)∩B(w_j,3ε/2)` satisfies `|y|² < 9ε²/4 - |w_i-w_j|²/4 ≤ ε²/4`, so the
right-hand side is `0`, and the left-hand side is not (`G = y`).
Correction: let `pr` be the nearest-point map, `{w_j}` an `ε/4`-net of `W` with separation `ε/4`, `B_i = {z ∈ N_ε(W) : |pr(z)-w_i| < ε/2}` for `i ≥ 1`, `B_0 = ℂⁿ∖closure(N_{ε/2}(W))` (the printed `B_0` is closed). Then `B_i ⊂ B(w_i,3ε/2)`, and `B_i∩B_j` is a union of whole normal discs of radius `ε`, on
each of which the one-variable inequality holds; the Jacobian is controlled by N-07. The gradients of the partition of unity are bounded because `pr` is Lipschitz (N-04). If `i` or `j` is `0`, use Lemma 4.2(b). In the last line `(B_i∪B_j)∩W` should be `(B(w_i,2ε)∪B(w_j,2ε))∩W`.

## N-14 (P). `h` near `W`: `p > 2` (p. 95)
Printed: "`h` is identically zero on a neighborhood of `W`". On `B_i`, `h = ∑_j G_ij ∂̄φ_j`, and `G_ij = F_i-F_j` vanishes on `W`, not near `W` (for `n ≥ 2`, near a point of `W` in two sets of the cover). The deduction of `he^{-ξ-ε_j|z|²} ∈ L²` falls.
Correction, by Hölder: `‖he^{-ξ-ε_j|z|²}‖₂ ≤ ‖he^{-ξ}‖_p ‖e^{-ε_j|z|²}‖_q`, `1/q = 1/2-1/p`, and `he^{-ξ} ∈ L^p` is Lemma 5.3. "It follows that `u_j → u`" holds for a subsequence only, and is not needed.

## N-15 (G). Berndtsson's theorem (p. 95)
It is applied to `ξ = φ+s_r`, which is `-∞` on `W`, while its constants are said to depend on upper and lower bounds for the curvature. Correction: `ξ = ψ_r+log|T|` with `√-1∂∂̄ψ_r ≃ ω`. Multiplication by `T` is an isometry of `L²(e^{-ψ_r})` onto `L²(e^{-ξ})` that maps holomorphic functions onto holomorphic
functions, because those in the second space vanish on `W`. So, if `v` is the minimal solution for the smooth form `h/T = ∑(G_ij/T)∂̄φ_j` and the weight `ψ_r`, `Tv` is the minimal solution `u` for `h` and `ξ`. The theorem for `ψ_r` gives `‖ue^{-ξ}‖_p ≤ C‖he^{-ξ}‖_p`, and `s_r ≤ 0`.
The formalisation also divides by `T`; it replaces Berndtsson's theorem by a localised `L²` estimate. `ψ_r` need not be of class `C²`: for `n = 1`, `√-1∂∂̄(log|T|)_r` is a multiple of `#(W∩D(z,r))`, which jumps. If smooth weights are wanted, replace `ψ_r` by a convolution `ψ'`, `0 ≤ ψ'-ψ_r ≤ C`, and `u` by `Tv'`, `v'` minimal for `ψ'`.
(The cited papers were not checked: neither the hypotheses of the theorem nor its exact statement.)

## N-16 (P). `h` near `W`: `p < 2` (pp. 95–96)
"Since `h` is supported away from the singularity of `ξ`" is false as in N-14. The conclusion `he^{-ξ} ∈ L^∞` is true: `|G_ij/T|^p e^{-pψ_r}` has integral `≤ C∫_W|f|^p e^{-pφ}` over `B_i∩B_j`, `G_ij/T` is holomorphic, and with the partition of unity of N-13 `B(z,ε/16) ⊂ B_i∩B_j` for `z ∈ supp φ_i∩supp φ_j`; use the sub-mean value property.

## N-17 (C). Theorem 1 for `1 ≤ p < 2` (pp. 81, 96)
The paper needs an estimate for `∂̄` for which it has no reference, and the corrected version leaves it so. The formalisation follows a route that does not need it, for all `0 < p ≤ ∞`: if `u` is the minimal solution for a weight `ψ` (norm `∫|u|²e^{-2ψ}`), `ue^{-2η}` is the minimal one for `ψ-η`; with `η = κ(1+|z-z₀|²)^{1/2}` one gets weighted
estimates around each `z₀`, a pointwise bound for `u`, and then all `p` (`blueprint/README.md`, M06, M16).
Theorem 3 uses Theorem 1 in `ℂ²` and is conditional in the same range; this is now said in its statement. Theorem 4 uses Theorem 1 only for `p = ∞`.

## N-18 (C). The constant in Theorem 1
The proof gives `‖Fe^{-φ}‖_p ≤ C‖fe^{-φ}‖_{L^p(W)}` with `C` depending only on `n`, `p`, `ε₀`, the bounds for `√-1∂∂̄φ`, and numbers `r, c > 0` with `D(W,z,r) ≤ 1-c` for all `z`. Theorems 3 and 4 need this. "An interpolation operator can be constructed with norm depending only on the density" (p. 104) is false, see N-29.

## N-19 (C, T). Section 6.1 (pp. 96–97)
"As in section 1, we replace `φ` by `φ_r`": nothing is replaced, `φ_r` is already in the definition of `D`. Proposition 6.1: the function `H` is minus that of Lemma 5.2; the integration over `W` needs the Jacobian of N-07 bounded below, so take `ε ≤ ε₀/2`; delete the wedge in `e^{-pφ}∧ωⁿ`. The constant `1/(2π)` is right.

## N-20 (E). `K*(W,φ)` (pp. 98–99)
Printed: `τ_n(W) → V` and `φ∘τ_n → ψ`. The weight `φ∘τ_n` belongs to `τ_n⁻¹(W)`, and with the printed definition Lemma 6.5 is false. Let `n = 1`, `∂∂̄φ` equal to `1` for `Re z < -1` and to `4` for `Re z > 1`, `W` of `3/2` times the local critical density, `τ_n(z) = z+n`. Then `D⁻(W) = 3/2`, but `τ_n(W)` converges to the sparse
part and `φ∘τ_n` to the large weight, so `D⁻_ψ(V) = 3/8`. Correction: `W_n = τ_n⁻¹(W)` in the definition and in the proof of Lemma 6.5.

## N-21 (G). Lemma 6.5 (pp. 98–99)
"For any `z` and `ε` there exists `r > 0`" does not bound `D⁻_ψ(V)`, a lower limit in `r`. The hypothesis gives more: there is `r₀(ε)` such that the inequality holds for all `r ≥ r₀` and all `z`, with `v` depending on `z` and `r`. For fixed `z, r` weak convergence gives `limsup ∫_{B(z,r)}Θ_{W_n}(v_n,v_n) ≤ ∫_{closed B(z,r)}Θ_V(v,v)`
(printed: "Hurwitz", with the open ball, which fails for `n = 1` if `V` meets the sphere). Let then `r` increase to `r'`: `D(V,z,r') ≥ (1-ε)α` for all `z` and `r' > r₀`.

## N-22 (G, T). Lemmas 6.3 and 6.4 (p. 98)
Lemma 6.3: `V` may be empty. The limit has multiplicity one because near each of its points `W_n` is a single graph (Prop. 3.2(A)); (R) passes to the limit and gives (F) with the same `ε₀` (N-04). Lemma 6.4: `√-1∂∂̄φ = ω` → `≃ ω`; "mutandi" → "mutandis"; `C_R^n` does not depend on the index `n`; "`√-1∂∂̄ψ_n` is uniformly Lipschitz" → "`ψ_n` is locally uniformly Lipschitz".

## N-23 (P). Lemma 6.7 (pp. 99–100)
Printed: "there is a direction `v` such that the density of `V` in the direction of `v` is greater than 1. We will work on the line `ℓ = ℂv`". The hypothesis gives a `v` that depends on `z` and `r`, and information on the average over all lines parallel to `v` in the ball, not on the line through `0`. (Also `V∩ℓ` need not be uniformly separated.)
(6) may fail on every line through `0`: `n = 2`, `V = Λ×ℂ`, `Λ` a lattice of density `3/π`, `0 ∉ Λ`, `ψ = |x|²+M|y-sx|²`, `s = ½+½sin(η log|z|)`, `M = 30`, `η` small. Then `D⁻(V) ≥ 3/2-O(η)`, but on `ℂ(1,s')` the quotient at radius `R` is about `3/2` divided by `1+M|s'-s(log R)|²`, with lower limit `≤ 0.18` for every `s'`
(computed numerically), and `ℂ(0,1)` does not meet `V`.
The lemma is true. Proof. Let `√-1∂∂̄ψ ≥ mω`, and `r, δ > 0` with `D(V,z,r) ≥ 1+2δ` for all `z`. Let `F ∈ BF^∞_ψ`, `F|V = 0`, `F ≢ 0`; `F = TG`. The average `u_r` of `u = log|F|-ψ` over `B(z,r)` is continuous and bounded above, so for `0 < η < δm` the function `u_r-η|z|²` has a maximum, at some `z₀`. There is a unit `v` with
`(Υ_V(z₀,r)-√-1∂∂̄ψ_r(z₀))(v,v) ≥ δm`. For this fixed `v`, `Υ_V(z,r)(v,v)` is lower semicontinuous in `z` (mass of open balls) and `√-1∂∂̄ψ_r(v,v)` is continuous; so `(log|T|)_r-ψ_r-η|z|²` is strictly subharmonic on `z₀+ℂv` near `z₀`, and `(log|G|)_r` is plurisubharmonic. This contradicts the maximum.
(No regularity of `Υ_V(·,r)` is needed; its continuity fails for `n = 1`.) In Lean: `lemma67`, for uniformly flat `V`, from `theorem2`.

## N-24 (K). The critical value in (6) (pp. 99–100)
Green's formula with the factor `4` means `Δ = ∂²/∂z∂z̄`; then `n(0,R)/∫Δφ` has critical value `2/π` (`φ = |z|²`: density `2/π`). (6) should read `> 2/π`, and the last quotient `≤ 2/π+K/R²`, which is what the previous display gives. The density of p. 99 must have the factor `π/2` to agree with that of p. 81.
In the corrected version these formulas disappear with N-23, and the number (6) is given to another inequality.

## N-25 (P, T). Lemma 6.9 (p. 101)
"Since `Σ` is sampling, `R` is onto and has closed range": `R` is injective with closed range; it is not onto in general (add a point to a sampling sequence). Only this is used. The existence of `k(z,σ)` is by the Hahn–Banach theorem. "We fix `p ∈ [1,∞)`" → `[1,∞]`.

## N-26 (K, T). End of the proof of Theorem 2 (p. 102)
Printed: "let `ε > 0` be such that `D⁻_φ(W) > 1+ε`". One needs `D⁻ > 1` for `φ+ε|z|²`. If `√-1∂∂̄φ ≥ Cω`, the new density is `≥ D⁻_φ(W)/(1+ε/C)`, so the condition is `D⁻_φ(W) > 1+ε/C`. For `φ = |z|²/10`, `D⁻ = 1.2`, `ε = 0.1` the printed condition holds and the new density is `0.6`.
In Lemma 6.10, `ε` must be less than half the separation of `Σ`; "Lemma 3.2" → "Proposition 3.2".

## N-27 (K). The constants in (9) (p. 104)
In the formula for `D(W,x,r)` the numerator lacks `π/2` (N-01; `Δ = ∂²/∂z∂z̄`, Lebesgue measures) and `φ` should be `φ_r`. If `Γ` has density `ρ`, `∑Area/Vol → ρ` but `#(Γ∩D(z,r))/r² → πρ`. So the right quotient is `#(Γ∩D(z,r))/(2r²)`. The printed (9), without the `2`, implies density `< 1/2`: sufficient, not sharp.
Slip: `|a_{jk}|^p e^{pφ}` → `e^{-pφ}`, twice.

## N-28 (E). The constant in (10) (p. 105)
For the same reason the printed (10) gives only density `> 1/2`, and Theorem 4 is false. Let `φ = |z|²+|w|²`, `Γ` a lattice of density `1.5/π`, all `Λ_j` equal to a lattice of density `2` (greater than critical with the density of p. 81 and with that of p. 99). Then `#(Γ∩D(z,r))/r² → 1.5` uniformly and (10) holds for some `r`. The Weierstrass function `σ` of `Γ`, normalised, satisfies `|σ(z)| ≤ Ce^{0.75|z|²}`, so
`F(z,w) = σ(z)` is a non-zero element of `BF^p_φ` that vanishes on `Σ`. Correction: `2r²` in place of `r²`.

## N-29 (E). Uniformity (pp. 104–105)
Let `φ = |z|²+|w|²`. Theorems 3 and 4 are false without the following hypotheses, even with the right constants.
* *Separation.* `Λ_j = {0,1/j}`, `Γ` sparse: all densities are `0`, but `Σ` is not uniformly separated.
* *Scale, Theorem 3.* `Λ_j = L∩D(0,j)`, `L` a lattice of twice the critical density: each `Λ_j` is finite, of density `0`. If `Σ` were interpolating, the `Λ_j` would be so with one constant, and in the limit `L` would be interpolating.
* *Scale, Theorem 4.* `Λ_j = L∖D(0,j)`, `Γ` a dense lattice: each `Λ_j` has lower density 2, but `Σ` has arbitrarily large holes around the points `(γ_j,0)`, and the functions `e^{2zγ̄_j-|γ_j|²}` violate the sampling inequality.

Correction: `Γ` uniformly separated (needed for `W` to be uniformly flat); the `Λ_j` uniformly separated with one constant; for one `s`, `(π/2)#(Λ_j∩D(w,s)) ≤ (1-ε)∫_{D(w,s)}Δ_wφ(γ_j,·)`, resp. `≥ (1+ε)`, for all `w` and `j`; (9) and (10) for some `r` with a factor `1-ε`, resp. `1+ε`; `φ` of class `C²`.

## N-30 (G). From (9) to `D⁺(W) < 1` (p. 104)
(9) is pointwise and at a fixed `r`; `D` uses `φ_ρ`, `ρ → ∞`. Let `S(H) = min_t H((1,t),(1,t)) = det H/H_{ww}`, a concave function, and `S_φ = S(√-1∂∂̄φ)`. So `Vol(B(x,ρ))S(√-1∂∂̄φ_ρ(x)) ≥ ∫_{B(x,ρ)}S_φ`. If `(γ,w) ∈ B(x,ρ)` then `D(γ,r)×{w} ⊂ B(x,ρ+r)`, hence
`(π/2)∑Area ≤ ∫_{B(x,ρ+r)}#(Γ∩D(z,r))/(2r²) ≤ (1-ε)∫_{B(x,ρ+r)}S_φ`. As `c ≤ S_φ ≤ 1/c`, `D(W,x,ρ) ≤ (1-ε)(1+c⁻²((1+r/ρ)⁴-1))`, and `D⁺(W) ≤ 1-ε`.

## N-31 (G). From (10) to sampling (p. 105)
Here the concavity of `S` goes the wrong way: `S(√-1∂∂̄φ_ρ)` may be larger than the average of `S_φ`, and (10) does not imply `D⁻(W) > 1`. Example: for `|z| < R` let `φ = |z|²+|w|²+2δ Re(z²e^{i Re(w)/R})`. There `S_φ ≤ g(z/R)`, `g(z) = 1-δ²|z|²/(1+δ|z|²/2)`, for all `w`,
but the average of `√-1∂∂̄φ` over `B(0,R)` is `ω`. Let `Γ` be such that (10) is almost an equality with `g(z/R)` in place of `S_φ`; then `D(W,0,R)` is about `(1+ε)` times the average of `g`, which is `< 1` for small `ε`. For `δ` small, a smooth cut-off `χ(z/R)` of the last term of `φ`, `χ = 1` on the unit disc, keeps `√-1∂∂̄φ ≃ ω`, uniformly in `R`; for `|z| ≥ R` take `Γ` denser, of density above `(1+ε) sup S_φ` in the normalisation of (10).
Do this on disjoint discs with `R → ∞`: then (10) holds with a uniform gap and `D⁻(W) < 1`.
Neither can one take weak limits of `φ`. The corrected version has a new Lemma 7.1, with an average `μ` that may act in the variable `z` only and without averages of `φ`:
if at each point `√-1∂∂̄((log|T|)^μ-Φ)(v,v) ≥ b > 0` for some unit `v`, `|Φ-φ| ≤ A`, then for `Q` entire, `Q|W = 0`, the maximum principle on `B(x₀,R)` gives `|Q(x₀)|e^{-φ(x₀)} ≤ e^{C-bR²/2} sup_{B(x₀,R+ρ)}|Q|e^{-φ}`. Apply it to `Q = F-E`, where `E` is the extension of `F|W` given by Theorem 1, `p = ∞`, for the
weight `φ+N|x-x₀|²`; for `R` large this gives `sup|F|e^{-φ} ≤ K sup_W|F|e^{-φ}`, with `K` depending only on the parameters.
Under (10), `Δ_z(log|σ|)^μ ≥ (1+ε/4)S_φ`, and `v` is the direction in which `S_φ` is attained. Lemmas 6.8–6.10 give `p < ∞` (first replace `φ` by `φ+κ|x|²`). The same lemma for `n = 1` gives the sampling inequalities for the `Λ_j` with one constant, which the paper does not prove either.

## N-32 (E). The example (p. 105)
Printed: `φ = |z|²+|z+w|²`, `Σ = {0}×Γ`, "the reader can check that condition (9) does not hold". In (9) the first sequence is then `{0}`, `Δ_zφ = 2`, `Δ_wφ = det = 1`, and (9) reads `1/(2r²) < 1/2`: it holds for `r > 1`.
Correction: `Σ = Γ×{0}` with the same weight, `W = ℂ×{0}`, `Γ` of density between `1/2` and `1` for `φ(z,0) = 2|z|²`. Then `Σ` is interpolating, while (9) would give density `≤ (1-ε)/2`. The "case of lattices mentioned above" is that of products `Γ₁×Γ₂`; there (9) is necessary for `φ = |z|²+|w|²`.

## N-33 (S). Theorem 2 without weak limits
Lemma 7.1 of the corrected version, with `μ` a smooth average over a ball of radius slightly larger than `r` and `Φ = φ^μ`, gives Theorem 2 for `p = ∞` directly and with explicit dependence of the constant. Lemmas 6.3–6.7 are then not needed. This is the route of the formalisation, which also avoids Lemmas 6.8 and 6.9:
it multiplies by `e^{2ε⟨z,w⟩-ε|z|²}` on `W` itself. Lemmas 6.3–6.10 are proved in Lean separately (`blueprint/M21_Omitted.md`).

## N-34 (T). Slips and references
p. 79 "contants", "Applicada" (address); p. 81 "correponds"; p. 82 "intergration"; p. 87 "form some"; p. 90 "rahter", and `≃ Id` → `≃ ω` in (4), in the next display and on p. 94; p. 90 "if and only if it is interpolating" → "(or sampling)"; from p. 92 on `φ` stands for `φ_r`; p. 92 `supp φ_i ∈ B_i` → `⊂`, `ε_0` → `ε_o`;
p. 96 "is one step" → "in one step"; p. 105 `{a_jk}` → `a_jk`. There is no Section 2; the numbering is kept in the corrected version.
References: [Ber-01] "t Weighted", "Plub."; [B-64] "certian"; [Dem-82] "holomorhpe"; [BO-95] "Ortega Cerdà", [MMO-03] "Ortega-Cerdá" → "Ortega-Cerdà". Hörmander's theorem (p. 95) is used without citation, and [Hor-90] is listed without being cited; [Seip-92], [Seip-93], [SW-92] are not cited either.

## N-35 (E). Necessity of the condition of Theorem 2 (p. 82, Introduction)
Printed: in dimension 1 the density conditions are also necessary; "it seems plausible that this is also the case in higher dimensions, but the question of necessity remains open". For sampling and general weights this is not so if `n = 2`: in the example of N-31 the hypersurface `W = Γ×ℂ` is sampling, and `D⁻(W) < 1`.
Reason. `Γ` is uniformly separated, so `W` is uniformly flat; `φ` is smooth and `√-1∂∂̄φ ≃ ω`; and (10) holds with a uniform gap. For this let `m(z) = g((z-a_k)/R_k)` on the discs `|z-a_k| < R_k`, `R_k = 2^k R_1`, and `m = sup S_φ` elsewhere. The order of the choices is `δ`, `ε`, the grid and `r`, and last `R_1`, with `r/R_1` small compared with `ε`. Choose `Γ` separated with
`#(Γ∩D(z,r))/(2r²) ≥ (1+ε)` times the mean of `m` on `D(z,r)`, up to a factor as close to 1 as we want, for some fixed `r` (put the right number of points in each square of a large grid). The mean of `m` on `D(z,r)` is at least `(1-O(r/R_k))S_φ(z,w)` for all `w`, also near `|z-a_k| = R_k`:
there `S_φ` varies only by `O(r/R_k)` on discs of radius `r`, and `m` jumps upwards when `z` leaves the disc. The step "`W` is sampling" in the proof of Theorem 4 (N-31) uses only these facts, not the `Λ_j`. On the other hand, `D(W,(a_k,0),R_k)` tends to at most about `(1+ε)` times the mean of `g` over the unit ball of `ℂ²`, which is `< 1` if `ε` is small.
What fails is the passage to large balls: `inf_z D(W,z,r) > 1` does hold in the example at a fixed scale `r`, because `√-1∂∂̄φ` varies only by `O(r/R_1)` on balls of radius `r`, but the direction in which `W` is dense changes slowly with the point.
The one-scale condition, `inf_z D(W,z,r) > 1` for some `r`, is sufficient for sampling: the proofs in N-23 and N-33 use one `r` only, and the statement in Lean `exists_sampling_constant` assumes the density condition at one scale only. For `n = 1` it is equivalent to `D⁻(W) > 1` (average over discs).
*Scope.* Only the condition `D⁻(W) > 1`, for sampling, `n = 2` and general weights. The example does not show that the one-scale condition is not necessary, and it says nothing about interpolation, nor about sampling for `φ = |z|²`.
That `W` is sampling depends on Lemma 7.1, and so on Theorem 1 for `p = ∞`; or else on Lemmas 6.6–6.10, since the one-scale condition passes to the pairs in `K*(W,φ)`, with a slightly larger `r`.
*In Lean*: `lowerDensity_not_necessary`, with `D⁻(W) < 1` and `W` sampling for all `0 < p ≤ ∞`. The points are put near a lattice with a step function in place of `m`, with some room at its jumps, and the one-scale condition is used in the form of Theorem 4 (`blueprint/M21_Omitted.md`, part E).

## N-36 (C, S). The Claim of p. 104
The Claim for interpolation needs both sequences not empty, which the paper does not say: `Γ₁×∅` is empty, so interpolating, for every `Γ₁`. For sampling this restriction is not needed. The paper assumes that the sequences are uniformly separated (beginning of Section 7); Lean needs it for `Γ₁` only.
The paper deduces the Claim from the characterization in one variable, which uses that the density conditions are necessary. This is not needed. Sampling: Tonelli and the functions `f(z)g(w)`, for all `0 < p ≤ ∞`. Interpolation, `1 ≤ p ≤ ∞`, "only if": restrict to a line. "If": let `F_λ` interpolate the data on `Γ₁×{λ}`, with control of the norm.
A function of `BF^∞` on `ℂ` is `∑_i F(ζ_i)e_i` up to a small error, with `ζ_i` a discrete set and `e_i` entire functions concentrated near `ζ_i`. Interpolate `λ ↦ F_λ(ζ_i)` on `Γ₂` by `G_i`; then `∑_i e_i(z)G_i(w)` interpolates the data up to a small error in `ℓ^p`, and iteration removes it.
