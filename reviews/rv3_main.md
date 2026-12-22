# Referee rv3 — main theorems: Defs, M13–M20

Read: the nine Lean files, blueprint M13–M20 (and M01, M02, M06–M12 for the interfaces), the PDF pp. 79–83 and 93–107.
"By hand" means that I redid the proof on paper. "Lean" means a compiled test in `scratch/rv3/` without `sorry` of its own (it may use the still-`sorry` statements of the project).
All nine files pass `lcheckfile` without errors.

## Verdicts
| Module | Verdict |
|---|---|
| Defs | accept |
| M13 RegularPair | accept; its proof uses `singularity_bounds` (M12), which is false as parsed (rv2, finding 1), so that must be repaired first |
| M14 LocalExtension | accept |
| M15 Patching | accept; proof step 4 needs a small repair (finding 1) |
| M16 Interpolation | accept; minor 2, 3, 4 |
| M17 MaximumPrinciple | accept; minor 3, 5 |
| M18 Sampling | accept; minor 2, 3 |
| M19 Lines | accept; minor 6 |
| M20 Sequences | accept; minor 7, 8 |

No blocker and no major in these files. I found no false statement among them.

## Findings (all minor)

### 1. M15(4), blueprint: normality of `A(0,y)` is not available
The proof writes `z = w + A(0,y)` in a `GraphChart` and uses that `A(0,·)` is normal to `W` at `w`. `GraphChart` only has `‖γ x‖ ≤ ‖x‖/4`, which does not fix the tangent space. (Same as rv2, finding 3.) The Lean statement is not affected.
**Fix (no chart needed):** by `infDist_lt_iff` with `δ = η` there is `w ∈ W` with `ν = z - w ∈ N_w = (ker dT(w))ᗮ`, `‖ν‖ < η`. `N_w` is a complex line (`dT(w) ≠ 0`); take a unit `e ∈ N_w`, `v = 4η e`. Then `ν + t v ∈ N_w`, `3η ≤ ‖ν + t v‖ ≤ 5η < ε` for `|t| = 1`, and `norm_lt_dist_of_normal` gives `dist(z + t v, w') ≥ 3η` for all `w' ∈ W`.
With this the circle argument is correct (see "Checked", M15).

### 2. M16, M18, M20, blueprint: measurability is needed for the norms
In the pinned Mathlib `eLpNorm f p μ = ∞` when `f` is not `AEStronglyMeasurable` (`LpSeminorm/Defs.lean:101`). So every conversion of `traceNorm` into an integral needs a measurability proof, which the blueprint does not mention. No statement becomes false or vacuous: for `f` holomorphic on `W` it holds (Lean: `IsHolomorphicOn.aesm` in `t3.lean`).
**Fix:** put into `Area.lean`, as public helper lemmas, `IsHolomorphicOn.continuousOn`, `IsHolomorphicOn.aesm`, and, for `p ≠ 0, ∞`, `fockNorm φ p F ^ p.toReal = ∫⁻ ofReal((‖F‖e^{-φ})^p.toReal)` and the same for `traceNorm`. In M20(3) say why `f` is measurable (`f = 0` off `W`, a countable union of closed lines).

### 3. M16–M20, blueprint: four facts used repeatedly without a lemma
**Fix:** state them once (Kernel or Area), before parallel work starts:
(a) for `φ` of class `C²`: `IsWeight m M φ ↔ 0 < m ∧ ∀ z v, m‖v‖² ≤ levi φ z v ≤ M‖v‖²` (used in M13(2), M17(2), M18(1), M19(7), M20);
(b) `IsWeight m M φ → 0 < m + N → IsWeight (m+N) (M+N) (φ + N‖· - z₀‖²)` (M17(2), M18(1));
(c) `|φ' - φ| ≤ C₁` gives `fockNorm φ p F ≤ ofReal(e^{C₁}) * fockNorm φ' p F`, and the same for `traceNorm` (M16(2), M18(2));
(d) the measure-preserving isometry `Cn 1 ≃ ℂ`, with `leviMass φ_γ w s v = ofReal(‖v‖² * lineMass φ γ w s)` for `C²` weights (M19(3), M20(1)).

### 4. M16(1), blueprint: `n = 0`
`weighted_submean` is applied with the bound `M + 1` and needs `0 ≤ M + 1`. For `n ≥ 1` a regular pair forces `M ≥ 0`; for `n = 0` it does not.
**Fix:** add "`n = 0` or `W = ∅`: `F = 0`".

### 5. M17(1): details for the implementer
* The name is `AnalyticOnNhd.log_norm_le_circleAverage_log_norm` (`TauCeti/Analysis/Complex/JensenFormula.lean`); check that this module is imported.
* `P_τ` is `C²` by `ContDiff.parametric_integral` (`Mathlib/Analysis/Calculus/ParametricIntegral.lean`), with `s₀ = k = closedBall 0 ρ` and `μ.restrict s₀ = μ` from `ae_mem`.
* `hρ : 0 ≤ ρ` in `norm_le_of_isDominating` is not needed mathematically (`ae_mem` and `isProbabilityMeasure` imply it). It can stay if the proof uses it for `0 < R`; otherwise the unused-variable linter complains about a frozen hypothesis. **Fix:** delete it, or tell the implementer to use it.

### 6. M19(5), blueprint: library name
There is no lemma `hausdorffMeasure_zero…count`. **Fix:** use `hausdorffMeasure_zero_singleton` and `lintegral_countable` (valid for every `h`, measurable or not, on a countable set), after `(2 * (1:ℕ) - 2 : ℝ) = 0`.

### 7. `theorem4_printed_constant_false`: true, but can be made more convincing
The paper is not consistent about the one-dimensional density. By p. 81 it is `(π/2)#/∫Δφ` (this is `hdens`); by p. 99 it is `#/∫Δφ`. For `Λ = ℤ[i]` the second ratio tends to `1`, so with the p. 99 reading the hypothesis "density `≥ 1 + ε`" of Theorem 4 fails in the example, and a reader could reject it. Also only `p = ∞` is treated.
**Proposed fix (optional):** take `Λ_γ = ½ℤ[i]` (`δ = 1/2`), replace the third hypothesis by the stronger `(1 + c) * lineMass … ≤ count (Λ γ) w s` (it implies the present one, since `π/2 > 1`), and conclude `∀ p : ℝ≥0∞, p ≠ 0 → ¬ IsSamplingSeq (fun x ↦ ‖x‖ ^ 2) p (lineSeq Γ Λ)`. The proof is unchanged: the data `f = 1` on `{p}×ℂ`, `f = 0` on `Γ×ℂ` has finite `traceNorm` for every `p`.

### 8. Docstrings of Theorems 3 and 4
**Fix:** say explicitly what differs from the paper: (i) `C²` weight; (ii) `Γ` separated (not implied by `Σ` separated); (iii) the densities of the `Λ_γ` are controlled at one common scale `s`; (iv) a uniform gap `c` in (9), (10); (v) `1/(2r²)` for `1/r²`; (vi) density means that of p. 81, not that of p. 99. With (vi) read as on p. 99, "density `≤ 1 - ε`" in Theorem 3 would not be sufficient, since the critical value is then `2/π`.

### 9. Stale root `.olean`
`import FockHypersurfaces` finds only `Defs` (the root `.olean` is of 08:05, older than the modules; `scratch/rv3/t0.lean`). **Fix:** rebuild the root with `scripts/lcheck` before anything is checked through it (challenge file, axiom checks).

## Checked

**Defs** (by hand; normalisations in Lean, `t2.lean`)
* `IsUniformlyFlat` is implied by (F), so the theorems are at least as strong as printed. `n = 0`: the zero set of a defining function is empty (Lean, `t3.lean`).
* `density` uses the same factor in numerator and denominator, so it is the `D(W,z,r)` of p. 81; `leviMass φ` lies in `(0,∞)` for `n ≥ 1`, `v ≠ 0`, `r > 0`, so there is no `0/0` or `∞/∞` problem for weights.
* Continuity in `IsWeight` is not a restriction. The norms are the paper's up to `p`-th roots and constant multiples of the measures; `p = ∞` uses honest suprema.
* `levi φ x v = Re ∑ Hᵢⱼ vᵢ v̄ⱼ` with `H = leviMatrix φ x` for symmetric second derivative; `leviMatrix ‖·‖² = 1`; `lineMass ‖·‖² γ w r = π r²` (all Lean).
* `seqNorm`, `IsInterpolatingSeq`, `IsSamplingSeq`, `lineSeq` agree with pp. 102–104 (`e^{pφ}` on p. 104 is a misprint for `e^{-pφ}`). `count` uses `ncard`, which is `0` for infinite sets; harmless, since all sets are separated.

**`theorem1`, `theorem2`** say what the paper says (p. 81), with `0 < p ≤ ∞` in place of `1 ≤ p ≤ ∞`. Both are derived in Lean from the quantitative forms (`t1.lean`), including limsup/liminf, `v = 0`, `n = 0` and `b = ∞`.

**M13** (by hand). `c', M', C₁` do not depend on `η`; only `C` does. The constants `cm/2` and `3cm/8` are right.

**M15, M16: constants.** `ρ, C_e` depend on `n, ε, M`; `η = ρ/64` therefore too, and not on `c, C₀`; `κ, C` depend on `n, ε, M, c, C₀`. In `exists_extension` the order is `(c', M', C₁)`, then `η(ε, M')`, then `C₀(η)`, then `κ, C`. This chain compiles in Lean (`t3.lean`, last example), so there is no circularity.

**M15: circle argument** (by hand). `z + t v ∈ B(w, ρ/8)` since `5η < 8η = ρ/8`; on `|t| = 1` the distance to `W` is `≥ 3η`, so `le_norm` applies; the weight `φ - L` has Levi form `≤ M‖v‖²` because `levi L ≥ 0`; the bound of `F_i, F_j` at `z + t v` is by the constants `B_i, B_j ≤ B z`, not by `B (z + t v)`. Correct. The two definitions of `g` agree off `W`, which is dense.

**M16: transfer to `L^p`** (by hand). `κ' = min(κq/4, 1)` gives `2κ'/q ≤ κ/2`, so `∫ B² e^{-κ|z-·|} ≤ C J(z)^{2/q}` and `(|F|e^{-φ'})^q ≤ C J` for every `q > 0`; no Hölder or Minkowski inequality is used, so `p < 1` is fine. `B` is bounded and measurable. `p = ∞` uses a constant `B`.

**M17** (by hand).
* `log 0`: excluded on the sphere by `ae_ne_zero`; at the centre `T z₀ G z₀ ≠ 0` may be assumed, and each circle meets the zeros of `Q` in finitely many points. `g_τ` avoids `log|G|`. The integrals exist by the field `integrable` and by continuity of `g_τ`.
* `U` is `C²`, and `levi U z v ≥ c/2 > 0` for some unit `v` at every `z`; so the maximum on `closedBall z₀ (R-ρ)` is on the sphere, and there `z + ζ ∈ closedBall z₀ R`. The constant `e^{C - (c/2)(R-ρ)²}` is right. `n = 0` is excluded by `exists_levi` (Lean).
* In `fockNorm_top_le`, `N` depends on `n, ε, m`; then `C_E` on `n, m+N, M+N, ε` and not on `z₀` (Lean, `t3.lean`); then `R` on `c, C, ρ`; then `η₀`. No circularity.

**M18** (by hand). `φ + (c/2)‖·‖²` is dominated with `c/2` and `C + cρ²/2`; the twist has `|f_z|e^{-φ_e} = |F|e^{-φ}e^{-e‖z-w‖²}`; the use of `trace_submean` and `‖z-w‖² ≥ ½‖z-ζ‖² - 1` is correct for all `0 < p < ∞`.

**M19, M20** (by hand).
* `∂∂̄ log|z| = (π/2)δ₀`, so `(π/2)·#/(πr²) = #/(2r²)`: `hdens`, `h9`, `h10` are normalised correctly. The paper's `Δ` is `∂²/∂z∂z̄` (p. 100, factor 4 in Green's formula; p. 104).
* `min_{v₁} levi φ x (v₀,v₁) = (det H/H₁₁)|v₀|²`, and `det H/H₁₁ ≥ m`; the minimal direction satisfies `|v₁| ≤ (M/m)|v₀|`.
* Theorem 3: the comparison `D(γ,r)×{ζ} ⊂ B(x,ρ+r)` and the choice of `ρ` are correct. Theorem 4: `μ` is supported on `ℂ×{0}`, and all fields of `IsDominating` hold. The slices are uniform in `γ` because `exists_extension`, `exists_sampling_constant` are uniform in `(φ,T)`.
* **`theorem4_printed_constant_false` is true as stated.** Its fourth hypothesis is (10) as printed on p. 105, multiplied by `Δ_zφ Δ_wφ` and with an additional factor `1 + c`, so it is stronger than the printed one. Numbers: `#(√2ℤ[i] ∩ D)/r² → π/2 > 1.1`; `#((√2ℤ[i] ∪ {p}) ∩ D)/(2r²) → π/4 < 0.9`; `(π/2)#(ℤ[i] ∩ D)/(πs²) → π/2 > 1.1`; the distance from `p = (1+i)/√2` to `√2ℤ[i]` is `1`. A numerical count at `r = 40` (40 random centres) gives `≥ 1.565` and `≤ 0.788` for the first two.

## NOTEBOOK candidates, compared with the PDF
Confirmed:
* p. 95, "`h` is identically zero on a neighborhood of `W`": the `G_ij` vanish only on `W`.
* p. 95: Berndtsson's constants need two-sided bounds for `∂∂̄` of the weight; `ξ = φ + s_r` is singular.
* Lemma 6.7: the direction `v` depends on `r` and on the ball, and `Υ(v,v)` averages over all parallel lines, not over the line through `0`.
* p. 101, "`R` is onto": should be "injective".
* (9), (10): factor 2. The printed (9) with a uniform gap is stronger than needed, hence sufficient; the printed (10) is not sufficient.
* p. 105, the example: for `Σ = {0}×Γ`, (9) reads `1/(2r²) < 1/2`, true for `r > 1`. With `Σ = Γ×{0}` and density relative to `φ(·,0) = 2|z|²` between `1/2` and `1`, (9) fails as claimed.

To add:
* p. 104, `e^{pφ}` for `e^{-pφ}` (twice).
* p. 104, the formula for `D(W,x,r)` lacks the factor `π/2`, and replaces the average `φ_r` by `φ`.
* pp. 99–100: with the density `#/∫Δφ` the critical value is `2/π`, not `1`; the last display on p. 100 drops the `2/π` of the previous one. This does not agree with the definition of p. 81.
