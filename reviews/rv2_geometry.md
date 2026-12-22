# Referee rv2 — geometry: M00 (Defs), M08–M13

Read: the seven Lean files, blueprint M08–M13 (and M01, M02, M14–M20 for the interfaces), the PDF pp. 79–93, 96–98, 101–102.
All seven files compile with `scripts/lcheckfile` (only `sorry` warnings). Test files: `scratch/rv2/n0.lean`, `scratch/rv2/sing.lean`, `scratch/rv2/lint.lean`.
"Checked" below means: proof redone by hand, unless a Lean file is named.

## Verdicts
| Module | Verdict |
|---|---|
| M00 Defs | accept |
| M08 Flat | accept; minor 3, 4, 8 |
| M09 Division | accept |
| M10 Area | accept; minor 5, 6 |
| M11 Kernel | **one false statement** (finding 2, only for `n = 0`, `M < 0`); minor 5 |
| M12 FlatMass | **one false statement** (finding 1); the blueprint proof is correct for the intended statement |
| M13 RegularPair | accept (needs finding 1 repaired); minor 7 |

## Findings

### 1. `singularity_bounds` (FlatMass) — BLOCKER, false as parsed
`avg k (…) z ≤ Real.log ‖T z‖ * ∫ ζ, k ζ + C` parses as `Real.log ‖T z‖ * ∫ ζ, (k ζ + C)`: the body of `∫` extends over `+`. (`#check` with `pp.parens`
in `scratch/rv2/sing.lean` shows it; `scripts/check_binders.py FockHypersurfaces` flags this binder, and no other in the project.)
Consequence for `n ≥ 1`: if `C ≠ 0` then `k + C` is not integrable, the Bochner integral is `0`, and the claim is `avg k log|T| z ≤ 0`; `T = e` (constant, `W = ∅`) contradicts it.
`must_be_zero` in `sing.lean` proves in Lean that `C = 0` is forced for `n = 1` (it uses only the still-`sorry` but true `IsCutoff.integral_pos`). With `C = 0` the claim is that `log|T|` equals its average at distance `≥ η` from `W`; by hand this is
false for `T = x₀` and `η < r₁`: at `x₀ = t`, `η ≤ t < r₁`, the difference is `∫ k(ζ) log⁺(|ζ|/t) dζ > 0`. So no `C` works when `η < r₁`, which is the case that is used (M15 takes `η ≤ ε/1024`).
**Fix:** `avg k (fun x ↦ Real.log ‖T x‖) z ≤ Real.log ‖T z‖ * (∫ ζ, k ζ) + C`.
With this parse the statement is true and the proof of M12(3) is complete: `C = C₁ r₂² K`, `C₁` from item 2 for radius `η/4`. It depends on `n, ε, η, k` only.

### 2. `IsWeight.abs_avg_sub_le` (Kernel) — BLOCKER (degenerate case), false for `n = 0`, `M < 0`
For `n = 0` all vectors are `0`, so `IsWeight m M φ` holds for every `M`, also negative. `φ = 0`, `m = 1`, `M = -1`, `k = 1`, `r₂ = 1`: the statement says `0 ≤ -1`.
Proved in `scratch/rv2/n0.lean` (theorem `bad`, no `sorryAx`). The blueprint argument "`M ≥ 0`" (M11(6)) needs a nonzero vector.
**Fix:** add the hypothesis `(hM : 0 ≤ M)`. (`[NeZero n]`, or `|M|` in the bound, also work.) The only users, M13(1) and M13(2), treat `n = 0` separately and have `0 < m ≤ M` for `n ≥ 1`. No change of `Defs` is needed.
The other statements of M11 with `M` contain the factor `‖v‖² = 0` when `n = 0`, and are true.

### 3. `GraphChart` / M15(4) — minor, interface
M15(4) uses, for the chart `(A,γ)` at `w`, that `A(0,y)` is normal to `W` at `w`. `GraphChart` does not contain this: `‖γ x‖ ≤ ‖x‖/4` does not fix the tangent space. It does follow from `exists_graph` (`‖γ x‖ ≤ ‖x‖²/ε`), but it is lost in `nonempty_graphChart`.
**Fix, either:** add the field `normal : ∀ y : ℂ, A (WithLp.toLp 2 (0, y)) ∈ (fderiv ℂ T w).toLinearMap.kerᗮ` (true for the `A` of M08(4); add it also to the conclusion of `exists_graph`);
**or** rewrite M15(4) without a chart: `ν = z - w ∈ N_w`, `v ∈ N_w` with `‖v‖ = 4η`; `N_w` is a subspace, so `ν + t v ∈ N_w` and `norm_lt_dist_of_normal` applies.

### 4. `nonempty_graphChart`, `levi_avg_le_add`, `singularity_bounds` — minor, superfluous hypotheses
`hρ : 0 < ρ` is not needed (for `ρ ≤ 0` the balls are empty: `noρ` in `n0.lean`; for `ρ > 0` it is not used by the proof). `h₂ : r₁ < r₂` is not used by the blueprint proofs of `levi_avg_le_add` and `singularity_bounds`.
The unused-variable linter does fire on theorem hypotheses (tested in `sing.lean`), and the implementers may neither change a frozen statement nor silence a linter.
**Fix:** delete these three hypotheses before the freeze, or allow `_` names for them.

### 5. `exists_isCutoff` and all "radial bumps" (M02, M10, M11) — minor, the proof as written does not work
M11(1) says that `ContDiffBump` is a function of the norm. In Mathlib it is built from `someContDiffBumpBase E := Nonempty.some _`, an arbitrary choice; only `f (-x) = f x` is available, so `circled` cannot be proved from it.
**Fix:** define `k ζ = Real.smoothTransition ((r'² - ‖ζ‖²)/(r'² - r₁²))`, `r₁ < r' < r₂` (`r₁ > 0`), which is visibly radial and smooth.
Also M02(1) and M10(4),(5) need such a kernel, but `exists_isCutoff` lives in M11, which imports M02 and is not imported by `Area`. **Fix:** move `IsCutoff`, `exists_isCutoff`, `isCircledKernel`, `integral_pos` to `Levi.lean`.

### 6. M10, Hausdorff measure — minor, detail for the implementer
`TauCeti…EuclideanSpace.volume_eq_smul_hausdorffMeasure` is stated for `EuclideanSpace ℝ (Fin k)`, not for `Cn m`. Transport it by an isometry `Cn m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2*m))`, or use uniqueness of Haar measure; and cast `((2*m : ℕ) : ℝ) = 2*(m+1) - 2`.
In 3, `h` need only be a.e.-measurable for `μH[d]` restricted to `W`: `IsHolomorphicOn` gives `ContinuousOn f (zeroSet T)`, `W` is closed, so `ContinuousOn.aemeasurable` applies; `Γ` is only continuous on the ball, so it is a.e.-measurable for the restricted measure. No modification of `f` is needed.

### 7. M12, M13 — minor, wording
* M12(1) "`dist(p,W) ≥ ρ/4`": for `W = ∅` Lean's `infDist` is `0`. Use `∀ w ∈ zeroSet T, ρ/4 ≤ dist p w`.
* M13(2) says that `leviMass(log|T|)` is finite "by M12(2)", but `exists_isDominating` (correctly) has no flatness hypothesis. Finiteness follows from `leviMass_log_le`. Delete the reference.
* M13(1), case `n = 0`: take `φ' = φ`, `L = log|T 0|`, `c' = 1`, `C = 1`. All fields hold, for every sign of `M'`.

### 8. `infDist_lt_iff` — minor, faithfulness
Proposition 3.1 also asserts that (2) is a diffeomorphism, holomorphic in the fibre variable. Lean has the bijection only. It is all that is used, but the docstring and README §1 should say "set-theoretic part of Proposition 3.1".

## The points singled out in the assignment
* **Hourglass** (M08(4)(a)). Checked. The strict inequality from item 2 gives `s² < ‖x‖² + (|y| - s)²` for `s < ε`; letting `s → ε` loses nothing. `h(x) < ε` because `‖x‖ < ε`. Domain (the full `ε`) and bound `‖x‖²/ε` are those of the paper.
* **Zero count** (b). Checked. `t(x,·) ≢ 0` because it has no zero in `h(a) < |y| < ε`; `MeromorphicOn.circleAverage_log_norm` exists and allows a zero at the centre; the difference for the two radii is `N log(ρ''/ρ')`. The ball `‖x‖ < a` is connected also for `m = 0`.
* **GraphChart constants.** `‖γ‖ ≤ ε/16` on `‖x‖ < ε/4`; Cauchy with radius `3ε/16` gives `1/3`. For `m = 0`: `γ 0 = 0`, `Lipschitz` is trivial, `mem_iff` says that `w` is the only point of `W` in the disc of radius `ρ`. True.
* **Exponent.** `(2 * n - 2 : ℝ)` is computed in `ℝ`; `n = 1` gives counting measure; `n = 0` gives `-2`, harmless as `W = ∅`.
* **Transfer to graphs.** `Γ` is `√2`-Lipschitz, its inverse `1`-Lipschitz, both used in the right direction; `W ∩ B(w,ρ) ⊂ Γ(B(0,ρ)) ⊂ W ∩ B(w,√2ρ)`, `√2ρ < 1`. Checked.
* **leviMass versus averages.** `ofReal(levi(avg k u)) ≤ leviMass u z r₂` (`k` is admissible in `B(z,r₂)`), `leviMass u z r₁ ≤ ofReal(levi(avg k u))` (`k = 1` on `closedBall r₁`, positivity). The two shell estimates have the right sign and the right volumes. `leviMass` of a weight is finite, so `toReal` is harmless. Checked.
* **Radii.** Theorem 1 uses a cut-off of `(r₁, r)`, `r₁ < r`; Theorem 2 one of `(r, r₂)`, `r < r₂`. Both are the correct choice. `c' = cm/2` and `c' = 3cm/8` are correct.
* **Degenerate parameters.** `m ≤ 0`: `IsWeight` is false. `M < m`: vacuous for `n ≥ 1`. `r ≤ 0`: `leviMass = 0`, `ball = ∅`, all statements true. `c > 1`: `ofReal (1-c) = 0`, covered by the reduction to `c ≤ 1/2`. `T` without zeros: all statements true (after fix 1). `T ≡ 0` is excluded by `IsDefining`. `n = 0`: only finding 2.
* **Quantifiers.** `exists_isRegularPair`: `c', M', C₁` before `η`, `C` after `η`, all before `φ, T`. This is what M16(2) needs (`η` from M15 depends on `M'`, then `C`). `exists_isDominating`: all constants before `φ, T`. Correct.
* **Singularity away from W.** Proof redone; correct, including Fubini `avg k' (avg k u) = avg k (avg k' u)` and the final use of M01(9) on `B(z, η/4)`, where `T ≠ 0`. Only the parse (finding 1) is wrong.
* **M09.** `AnalyticAt.exists_weierstrassDivision` exists (on `E × ℂ`, order `d`), as used. `eq_zero_of_integrableOn` with `u = 1` is Lemma 4.2 (c). Checked, also for `n = 1`.

## NOTEBOOK candidates (mistakes of the paper)
1. **P. 87, Remark: "the graph of any polynomial in `(n-1)` variables is a uniformly flat hypersurface" is false for `n = 3`.** Take `x₃ = x₁²x₂`. At `w± = (±s, s⁻², 1)` the vector `ν± = (s²/2)(∓2/s, -s², 1)` is normal,
   `w₊ + ν₊ = w₋ + ν₋ = (0, s⁻² - s⁴/2, 1 + s²/2)`, and `‖ν±‖² = s² + s⁸/4 + s⁴/4 → 0` as `s → 0`. So the normal discs of every radius `ε` intersect. (The coordinate identities for `w±` and the first coordinate are checked in `lint.lean`; the rest by hand.) I did not decide the case `n = 2`. Nothing in the paper depends on the remark.
2. P. 86: `|∂²f/∂xᵢ∂xⱼ| ≤ 9/ε₀²` at `0` should be `C/ε₀` (from `|f| ≤ |x|²/ε₀`; the printed bound has the wrong homogeneity). Harmless: `α` may depend on `ε₀`.
3. Pp. 87–89: `c(n) = 1/(πⁿ2ⁿ(n-1))` and the Newton potential `|z-ζ|^{2-2n}` make no sense for `n = 1`, which the theorems include; the logarithmic kernel is needed there. (Bypassed here.)
4. Pp. 80, 88: `Υ_W = [W] * 1_B/Vol` and `√-1∂∂̄s_r = [W] - …` lack the factor `π` that formula (3) has. (STATE.md already records this for `Υ_W`.)
5. The gap in the proof of Prop. 3.2 (A), already in STATE.md, is confirmed: the "vertical secant" argument on p. 84 is not a proof for `n ≥ 3`. The counting argument of M08 repairs it.
