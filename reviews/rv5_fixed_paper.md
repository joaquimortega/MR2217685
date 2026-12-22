# Referee report rv5: corrected version of Ortega-Cerdà, Schuster, Varolin (MR2217685)

Read: `fixed/hypersurfaces_fixed.tex` / `.pdf` (23 pp.), the red version, `fixed/original_matched.tex`, `NOTEBOOK.md`, `FockHypersurfaces/Sequences.lean`, `Defs.lean`.
Scripts: `scratch/rv5/strip.py`, `d.py` (difference with the original after removing `\chg`, `\del`, `\cut`), `num.py` (constants).

## Verdict
**Accept after minor corrections. No blocker, no major finding.** No corrected statement was refuted, and all new proofs are correct up to the points below. The findings concern
hypotheses of quoted theorems, honest scope of Theorem 3, one false convention and one inexact example in the NOTEBOOK, and slips.

Not verified: the exact statements in [Ber-97], [Ber-01], [Lin-01] (Lemma 6, Prop. 19), Beurling, Bishop. I had no access to them. The form of Berndtsson's theorem that is used is true
(finding 1), so this affects the citation only.

## Findings

### 1. (minor) Section 5.3, case p > 2: regularity of the weight in Berndtsson's theorem
`ψ_r` is not of class C² in general: for `n = 1`, `√-1∂∂̄(log|T|)_r` is a multiple of `#(W ∩ D(z,r))`, which jumps. `√-1∂∂̄ψ_r ≃ ω` holds only as a current with bounded coefficients.
The text applies the theorem to `ψ_r` without comment, and N-15 admits that the hypotheses were not checked. The inequality used is true (localised L² estimate as in `blueprint/M06`, then
the sub-mean value property), but a theorem quoted for smooth weights does not cover it literally. A convolution solves this. It also makes unnecessary the transfer of minimality from
`u` to `u/T`, where the text does not say why `∂̄(u/T) = h/T` holds across `W`.
Insert after "`and $\vp\ge\xi$.`" (inside the same parenthesis and `\chg`):
```tex
If one prefers a smooth weight, let $\psi'$ be the convolution of $\psi_r$ with a smooth radial probability
density supported in $B(0,1)$. Then $\ii\ddbar\psi'\simeq\omega$ with the same constants and
$0\le\psi'-\psi_r\le C$. If $v$ is the solution of $\dbar v=h/T$ of minimal norm in $L^2(e^{-\psi'})$, then $u=Tv$
satisfies $\dbar u=h$, $u|W\equiv0$ and the same estimates, and this is all that is used below.
```

### 2. (minor) Theorem 3: the range 1 ≤ p < 2 is conditional, and this is not said
Theorem 3 is stated for `BF^p` without a restriction. Its proof uses Theorem 1 in `C²`, which for `1 ≤ p < 2` is proved only modulo the missing estimate for `∂̄`. (On the lines, `n = 1`,
the estimate is Christ's theorem.) Theorem 4 needs Theorem 1 only for `p = ∞`, so it is not affected. Add after the proof of Theorem 3:
```tex
\chg{(For $1\le p<2$ this proof depends, like that of Theorem \ref{interp-thm}, on the estimates for $\dbar$ that
we have assumed in Section \ref{interp-section}. Theorem \ref{seq-samp-thm} below does not depend on them.)}
```
In NOTEBOOK, "Main results", replace "Theorems 1 and 2 stand; their proofs need repairs" by "Theorems 1 (for `1 ≤ p < 2` still modulo the estimate for `∂̄` that the paper assumes, N-17) and 2
stand; their proofs need repairs".

### 3. (minor) Section 7.2, text before Lemma 7.1: "it does not give a lower bound for D(W,x,ρ)"
(The example in this finding does not prove the claim: see the Addendum, B.)
Inexact. (10) does give a lower bound: `D(W,x,ρ) ≥ (1+ε)c²(1-o(1))`. What fails is `D^-(W) > 1`. This does fail: on large balls take `φ = |z|²+|w|²+2Re(δ w̄z²)`, suitably scaled; `S_φ` is a
function of `z` only, and its average is smaller than `S` of the average (`0.88` against `1` for `δ = 0.3` on the unit ball). Replace the first sentence by
```tex
Condition \eqref{split-density-samp} is a pointwise condition on $\ii\ddbar\vp$, and it does not imply that
$D^-(W)>1$, because $D(W,x,\rho)$ is defined with the averages $\vp_\rho$: since $S$ is concave,
$S(\ii\ddbar\vp_\rho)$ may be larger than the average of $S_\vp$.
```

### 4. (minor) Lemma 5.3 for p = ∞
The lemma and its proof are written with integrals. The case `p = ∞` is now more important, because Lemma 7.1, and so Theorem 4, rests on it. It is true: `|G_ij/T|e^{-ψ_r}` on a normal disc is
controlled by its values on `1/2 < |t| < 1` by the maximum principle. Add at the end of the proof of Lemma 5.3:
```tex
\chg{For $p=\infty$ the integrals are replaced by suprema, and the one variable fact is the maximum principle for
$f/g$.}
```

### 5. (minor) Lemma 6.3: "so that V satisfies (F)"
The displayed inequality gives injectivity of `(z,ν) ↦ z+ν` and the nearest point, but (F) asks for a diffeomorphism. This is true, because (R) also gives `‖H‖ ≤ 1/ε_o`, so the Jacobian does not
vanish. The same remark is missing in N-04 ("Conversely (R) … implies (F)"). Replace "so that $V$ satisfies (F) with the same $\ve _o$" by
```tex
so that the map in {\rm (F)} is injective for $V$. By \eqref{reach} the matrix $H$ in the proof of Proposition
\ref{flat-properties}(B) satisfies $\|H\|\le1/\ve _o$ at each point of $V$, so the Jacobian of the map does not vanish. It
is onto because $V$ is closed. Hence $V$ satisfies (F) with the same $\ve _o$.
```

### 6. (minor) Proof of Proposition 3.1: index
"Now, the vector `\overline{dT (z)}` is orthogonal to `T_{W,z_o}`" (slip of the original, not corrected). Replace by
```tex
Now, the vector $\overline{dT (\chg{z_o})}$ is orthogonal to $T_{W,z_o}$.
```

### 7. (minor) NOTEBOOK N-17: wrong in the convention of the paper
"if `u` is the minimal solution for a weight `ψ`, `ue^{-η}` is the minimal one for `ψ-η`" holds when the norm is `∫|u|²e^{-ψ}` (convention of the blueprint, M06). In the paper, and in N-15, the norm
in `L²(e^{-ψ})` is `∫|u|²e^{-2ψ}`, and then `ue^{-η}` is minimal for `ψ-η/2`: `∫ue^{-η} \bar g e^{-2ψ+η} = ∫u\bar g e^{-2ψ}`. Replace by: "if `u` is the minimal solution for a weight `ψ` (norm
`∫|u|²e^{-2ψ}`), `ue^{-2η}` is the minimal one for `ψ-η`".

### 8. (minor) NOTEBOOK N-28: the example does not cover both normalisations
The `Λ_j` have density `3/π`. With the density of p. 81 this is `3/2 > 1`. With the density printed on p. 99 (without `π/2`) it is `3/π = 0.955 < 1`, and the hypothesis of Theorem 4 fails. The
Lean statement `theorem4_printed_constant_false` uses the second normalisation, so this example does not prove it. Replace "all `Λ_j` equal to a lattice of density `3/π`" by "all `Λ_j`
equal to a lattice of density `2` (greater than critical with the density of p. 81 and with that of p. 99)". Nothing else changes.

## What was checked and found correct
* **Changes.** After removing the marked insertions, the only unmarked differences with `original_matched.tex` are a label, thin spaces and bars. No correct statement was changed without need.
* **Constants.** `ωⁿ = n!2ⁿdV`; `√-1∂∂̄log|T| = πΘ_W`; trace of `Υ_W` = `(π/2)`Area/Vol; `c(n)` (numerically for `n = 2,…,6`) and `π⁻¹log` for `n = 1`; `1/(4nV(r))`; `(√-1)ⁿ/2ⁿ`; `1/(2π)` in
  Prop. 6.1; critical density `2/π`; `2r²` in (9), (10); `15/8`; `1+ε/C`.
* **(R) and the Lipschitz constant** `ε_o/(ε_o-ε)`. Prop. 3.1.
* **Prop. 3.2(A)**: hourglass, `|y| ≤ h(x)`, the count of zeros, all `n ≥ 2`. **(B)**: the matrix of `Φ*` (compared with finite differences), `J(0,t) = det(I-|t|²HH*)`, `‖H‖ ≤ 1/ε_o`, the ball `B(z,R+αε_o)`.
* **Remark on polynomials**: the counterexample `x₁²x₂`, and the positive cases (degree ≤ 2; `n = 2`).
* **Lemma 4.2(b)**, both cases. **Prop. 5.1**: radii.
* **Cover of Section 5.3**: `B_i ⊂ B(w_i,3ε/2)`, whole discs, supports in `B_i`, Lipschitz constant 2, `B(z,ε/16) ⊂ B_i∩B_j` also for `i = 0`; Lemma 5.3 with the Jacobian `≥ (3/4)^{n-1}`.
* **Theorem 1**: isometry by `T`; Hölder with `1/q = 1/2-1/p`, also `p = ∞`; `p < 2`: sub-mean value property. Remark on the constants.
* **Lemmas 6.4, 6.5** (`τ_n⁻¹(W)`, uniform `r₀`, closed ball, `r ↑ r'`), **6.7** (maximum principle, semicontinuity of `Υ_V(·,r)(v,v)`), **6.9**, **6.10**, end of the proof of Theorem 2.
* **Theorem 3**: formula for `D(W,x,ρ)`, concavity of `S` (numerically too), Fubini, `c^{-2}((1+r/ρ)⁴-1)`.
* **Example**: `Δ_zφ = 2`, `Δ_wφ = det = 1`; (9) gives density `≤ (1-ε)/2`.
* **Lemma 7.1**: (12) with `2A+ρ²/c-bR²/2`; `N = 2C₁`; `B ≤ C₂(4+e^{N(R+ρ)²})β`. **Theorem 4**: `|t| ≤ c^{-2}`, `κ`, `(r/r')²`, `b = εc/(4+4c^{-4})`, last display, uniformity in `j`.
* **Lean.** `theorem3`, `theorem4` have the same hypotheses as Theorems 3 and 4 ((9), (10) multiplied by `Δ_zφΔ_wφ`; index `1` is `w`; `c` is `ε`). They claim more in `p`: all `0 < p ≤ ∞`, without the
  condition for `p < 2`. `theorem4_printed_constant_false` is a true statement (see finding 8 for the example). All three are still `sorry`.
* **NOTEBOOK.** All entries N-01 to N-34 were read against the original. The claimed mistakes are mistakes, and the counterexamples in N-08, N-13, N-20, N-23, N-26, N-28 (density of p. 81), N-29, N-32
  are right, except for findings 2, 5, 7, 8. In N-23 I checked the bound `1.5/(1+30/4) = 0.176` by hand, not the simulation in `scratch/rv4`.

## Attempts at counterexamples (all failed)
Theorem 3/4: empty `Γ`, `ε ≥ 1`, `Λ_j` finite, `Λ_j = {0}`, holes, non-constant `φ_{z\bar w}`. Lemma 7.1: `W` empty, `μ` singular, `P = -∞` at points. Prop. 3.2(A): `n ≥ 3` with vertical tangents.
Lemma 6.5: empty `V`, `V` meeting the sphere. Lemma 5.3: `i = 0`, points `w_i, w_j` almost at distance `ε`.

## Addendum: the two passages written after this report

### A. Section 5.3, p > 2 (tex lines 1059–1077), and N-15: correct, no change needed
* **Spaces.** The norm in `L²(e^{-ψ})` is `∫|·|²e^{-2ψ}`, and `|T|e^{-ξ} = e^{-ψ_r}`. So `h ∈ L²(e^{-ξ})` is the same as `h/T ∈ L²(e^{-ψ_r})`, and `v` exists by Hörmander's theorem. `Tv ∈ L²(e^{-ξ})`.
* **Across `W`.** `h/T` is smooth, so `v` is smooth on `ℂⁿ`, and `∂̄(Tv) = T·(h/T) = h` everywhere. Nothing has to be removed. The earlier version divided `u` by `T`; the new one does not need this.
* **Minimality.** An entire `g ∈ L²(e^{-ξ})` vanishes on `W`, so `g = Tk` with `k` entire in `L²(e^{-ψ_r})`, and `⟨Tv,Tk⟩_ξ = ⟨v,k⟩_{ψ_r} = 0`. The solution orthogonal to the entire functions is unique, so `Tv = u`.
  In particular `u|W = 0` directly.
* **Convolution.** Same curvature bounds; `0 ≤ ψ'-ψ_r ≤ C`; `|Tv'|e^{-ξ} = |v'|e^{-ψ_r} ≤ e^C|v'|e^{-ψ'}` and `|h/T|e^{-ψ'} ≤ |h/T|e^{-ψ_r}`. So the estimates hold with `e^C C_p`. The same works for
  `ψ'+ε_j|z|²`, with constants independent of `j`, and "all that is used below" is right.
* N-15 says the same, and says honestly that the cited papers were not checked.

### B. N-31: the objection is right, and so is the new example. My finding 3 was wrong on this point
**Objection: right.** In finding 3 I wrote "This does fail: on large balls take `2Re(δ w̄z²)`". That is only a computation on one ball, not an example. The mixed derivative `2δz` is unbounded. A cut-off
in `z` produces `w̄∂_z∂_{z̄}(χz²)`, unbounded in `w`. A cut-off in `w` leaves points with the same `z` and `S_φ = 1`, and since `#(Γ∩D(z,r))` does not depend on `w`, (10) then forces density `≥ 1+ε`, and nothing is gained.
(The TeX that I proposed in finding 3, now in Section 7.2, claims only that (10) does not imply `D^-(W) > 1`. It is true, by the new example.)

**New example: right.** For `|z| < R`, `ζ = z/R`, `e = e^{i Re(w)/R}`:
`φ_{z\bar z} = 1`, `φ_{w\bar w} = 1-(δ/2)Re(ζ²e)`, `φ_{z\bar w} = iδζe`. Hence `S_φ = 1-δ²|ζ|²/(1-(δ/2)Re(ζ²e)) ≤ g(ζ)` for all `w`.
* *Average.* The rotation `z ↦ e^{iθ}z` kills the averages of `ζe` and `ζ²e`, so the average over `B(0,R)` is `ω`, and `D(W,0,R) → (1+ε)·avg g < 1` for small `ε`.
* *Cut-off in `z`.* It is bounded in `w`, because the perturbation is `2δRe(χ(z/R)z²e)`. The bounds `≃ ω` hold for `δ` small, uniformly in `R`. For `|z| ≥ R` one takes `Γ` denser. `B(0,R)` does not see this.
* *Conclusion.* With discs `R_k → ∞` around `a_k`, `D(W,(a_k,0),R_k) ≤ 1-η` for all large `k`, so `D^-(W) ≤ 1-η`.

**Numerically** (`scratch/rv5/n31.py`; Levi form checked by finite differences; cut-off `C²`, `χ = 1` for `|ζ| ≤ 1`, `0` for `|ζ| ≥ 2`):
| δ | eigenvalues, `|ζ|<1` | eigenvalues, annulus | avg `g` |
|---|---|---|---|
| 0.05 | 0.936, 1.064 | 0.544, 1.456 | 0.99918 |
| 0.1 | 0.872, 1.128 | 0.088, 1.912 | 0.99675 |
| 0.2 | 0.744, 1.256 | **-0.824**, 2.824 | 0.98731 |

With `δ = 0.1` and an explicit separated `Γ` (radial image of a lattice, 7.3 million points, `R = 1500`, `r = 200`; density outside `|z| < R` larger than `sup S_φ = 1.891`): the minimum over 1200 random
centres `z`, `|z| < R`, of `#(Γ∩D(z,r))/(2r²g)` is `1.0016`, and `D(W,0,R) = 0.9987 < 1`. (The minimum is sampled, not proved.) The table shows that `δ` has to be small for the cut-off; N-31 does not say it.

**Optional replacement** (N-31, precision only). Replace "Cut off in `z` and do this on disjoint discs with `R → ∞`." by:
"For `δ` small, a cut-off `χ(z/R)` in `z` keeps `√-1∂∂̄φ ≃ ω`, uniformly in `R` (there is no factor `w`); outside `|z| < R` take `Γ` of density above `(1+ε) sup S_φ`. Do this on disjoint discs with
`R → ∞`: then (10) holds and `D⁻(W) < 1`."

### C. New finding (minor, but of interest): the Introduction on necessity, tex lines 283–284
In this example (10) holds with a gap, so `W = Γ×ℂ` **is** sampling for all `p`, by the proof of Theorem 4 (which uses Lemma 7.1, and so Theorem 1 for `p = ∞`), and `D^-(W) < 1`. So the condition
`D^-(W) > 1` of Theorem 2 is not necessary when `n = 2`, for general weights. The sentence "It seems plausible that this is also the case in higher dimensions, but the question of necessity remains
open" is therefore wrong for sampling. The example says nothing about interpolation or about `φ = |z|²`. Neither the paper nor the NOTEBOOK mentions it. Add after "remains open.":
```tex
\chg{(Added in 2026: for sampling and general weights the condition is not necessary if $n=2$. There are $\vp$
and $W=\Gamma\times\C$ that satisfy \eqref{split-density-samp}, so that $W$ is sampling by the proof of Theorem
\ref{seq-samp-thm}, but $D^-(W)<1$; see the entry N-31 of \texttt{NOTEBOOK.md}. We do not know the answer for
interpolation, nor for $\vp=|z|^2$.)}
```
and at the end of the example in N-31: "By Theorem 4 (its proof) this `W` is sampling, so `D⁻(W) > 1` is not necessary in Theorem 2 for general weights, against what p. 82 calls plausible."

## Addendum 2: necessity in the Introduction, N-31 (completed), N-35
Script: `scratch/rv5/n35.py`.

### D. The claim "`W` is sampling although `D^-(W) < 1`": correct
* **Quantifiers in `r`.** `D^- = liminf_{r→∞} inf_z D(W,z,r)`. For `D^-(W) < 1` it is enough to have one sequence `r = R_k → ∞` with `inf_z D(W,z,R_k) ≤ 1-η`; it is not needed for every `r`. One fixed `φ` and one fixed `Γ`
  with a single disc would not do. N-31 and N-35 take infinitely many disjoint discs with `R_k → ∞`, with the same `δ, ε`, so `η` does not depend on `k`. This is right.
* **More is true.** If `R_k = 2^k R_1` (all `k ≥ 1`; e.g. `a_k = 10·2^k R_1`, supports in `|z-a_k| < 2R_k`, disjoint), then `inf_z D(W,z,r) ≤ 1-η'` for **every** `r ≥ R_1`: choose `k` with `R_k/2 ≤ r ≤ R_k`. On `B((a_k,0),r)` the average of
  `√-1∂∂̄φ` is still `ω`, and the mean of `g` is at most its value for `r = R_k/2` (`δ = 0.1`: `0.99917`, `0.99838`, `0.99674` for `r/R_k = 0.5, 0.7, 1`). So a `limsup` in the definition would not help.
* **Gap across `|z-a_k| = R_k`.** Right. If `z` is inside, `m(z') ≥ S_φ(z',w) ≥ S_φ(z,w)-O(r/R_k)` for `z'` inside, and `m(z') = sup S_φ` outside. If `z` is outside, the same two cases. Numerically (`δ = 0.1`, `R = 1500`, `r = 200`, 250 random centres in each
  range), the minimum of `#(Γ∩D(z,r))/(2r²)` divided by `sup_w S_φ(z,w)` is `1.0016` for `|z|/R < 0.85`, `1.0017` for `0.85–1`, `1.198` for `1–1.2`.
* **`Γ` separated.** Right: the density is bounded, and the points can be spread evenly in each square, away from its sides. The errors are `O(ℓ^{-2})` from rounding and `O(ℓ/r)` from the squares of side `ℓ` cut by the circle.
* **`W` is sampling, second proof.** I was sceptical of Lemma 7.1 as the only support, so I looked for another argument. The proof of Lemma 6.7 uses **one** scale `r` only. Here `φ` is almost constant-coefficient at scale `r`, so `S(√-1∂∂̄φ_r(x)) ≤ S_φ(x)+O(r/R_1)`
  and `D(W,x,r) ≥ 1+ε/4` for all `x`, for this fixed `r`. This passes to `K^*(W,φ)`, so all pairs are determining, and Lemmas 6.6 and 6.8–6.10 give sampling for all `p`. This does not use Lemma 7.1 or Berndtsson's theorem (it uses Beurling's lemma).
* **One omission in N-35** (minor): the order of the choices. `(1+ε)(1-O(r/R_k)) > 1` needs `r/R_k` small compared with `ε` for **all** `k`. Replace "`R_k → ∞`, and `m = sup S_φ` elsewhere" by:
  "`R_k = 2^k R_1`, and `m = sup S_φ` elsewhere. The order of the choices is `δ`, `ε`, the grid and `r`, and then `R_1`, with `r/R_1` small compared with `ε`".

### E. (minor, but should be changed) What the example refutes, and what it does not
In the example `inf_z D(W,z,r) > 1` **does** hold at the fixed scale `r` (see D). What fails is the passage from `r` to larger scales. For `n = 1` it is automatic (average the inequality over discs); for `n ≥ 2` the direction `v` changes with the point. So the
natural condition
`(*)  inf_z D(W,z,r) > 1 for some r`
is weaker than `D^-(W) > 1` for `n ≥ 2`, equivalent to it for `n = 1`, and still sufficient (N-33; or the proof of Theorem 2, with the one-scale remark above). The example does not contradict the necessity of (*). A reader of the present text would think that the
expectation of the authors is refuted in substance; what is refuted is the form with `r → ∞`. The paper should say this.

### F. (minor, but should be changed) The new words "and for sampling with the weight |z|²"
The authors did not say this about the special case, and the same mechanism speaks against it. For `φ = |x|²`, `D(W,x,r)` is the largest eigenvalue of `Υ_W(x,r)`, a convex function, so averages can lower it when the direction changes slowly. Example at the level
of forms: `Λ = p(z)+b|w|²+2D Re(z²e^{i Re(w)/R})`, `p_{z\bar z} = 1+e-c|z/R|²` for `|z| < R`, with `D = 0.1`, `e = 0.001`, `c = 0.018`, `b = 1/2`. Numerically, `√-1∂∂̄Λ ≥ 0.43ω`, its largest eigenvalue is `≥ 1.001` at every point, and its average over
`B(0,R)` has largest eigenvalue `0.995 < 1`. A uniformly flat `W` with `Υ_W(x,r)` close to `√-1∂∂̄Λ` would satisfy (*) and `D^-(W) < 1` for the weight `|x|²`. I expect that such `W` exists (zero sets of peak-section sums with quantitative transversality, as in
Donaldson's construction), but I have **not** proved it. So the case `|z|²` is open, and the text should not call it plausible.

**Replacement for tex lines 283–288** ("It seems plausible … `NOTEBOOK.md}).}`"), for E and F together:
```tex
It seems plausible that this is also the case
in higher dimensions\chg{ for interpolation}, but the question of necessity remains open. \chg{For sampling with general
weights the condition $D^-(W)>1$ is not necessary if $n=2$: there are $\vp$ and $W=\Gamma\times\C$ that satisfy
\eqref{split-density-samp}, so that $W$ is sampling by the proof of Theorem \ref{seq-samp-thm}, but $D^-(W)<1$. In this
example $\inf_zD(W,z,r)>1$ for some fixed $r$. This condition is also sufficient for sampling; it is equivalent to
$D^-(W)>1$ if $n=1$, but weaker if $n\ge2$, because the direction $v$ may change slowly with the point. We do not know
whether it is necessary, nor whether $D^-(W)>1$ is necessary for the weight $|z|^2$ (see the entries N-31, N-33 and N-35
of \texttt{NOTEBOOK.md}).}
```
**Replacement in N-35** for "What fails is the use of averages of `φ` over large balls; the direction in which `W` is dense may change slowly with the point." and the next sentence "This says nothing about interpolation, nor about sampling for `φ = |z|²`.":
"What fails is the passage to large balls: at the fixed scale `r`, `inf_z D(W,z,r) > 1` holds in the example, but the direction in which `W` is dense changes slowly with the point. The condition `inf_z D(W,z,r) > 1` for some `r` is sufficient (N-33), it is equivalent to
`D⁻(W) > 1` for `n = 1`, and the example does not say that it is not necessary. It says nothing about interpolation. For `φ = |z|²` the question is open; there too the largest eigenvalue of an average may be smaller than those of the forms averaged."

### G. N-31 as completed: correct
The cut-off, "`δ` small", the denser `Γ` outside and "disjoint discs with `R → ∞`" are right and sufficient. No change needed.
