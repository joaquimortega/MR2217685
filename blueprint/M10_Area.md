# M10 Area — the area measure (Props. 3.2 (B), 6.1, inequality (8))
Depends on: M01, M08. `n = 0`: `W = ∅`. Let `n = m+1`, `d = 2m = 2n - 2`, `ρ = min(ε/16, 1/4)`, and for `w ∈ W` a chart `(A, γ)` of size `ρ`; `Γ(x) = w + A(x,γ(x))`, `‖x‖ < ρ`. `Γ` is `√2`-Lipschitz, and `‖Γ(x) - Γ(x')‖ ≥ ‖x - x'‖`. `W ∩ B(w,ρ) ⊂ Γ(B(0,ρ)) ⊂ W ∩ B(w, √2ρ)`.
Real dimension of `ℂᵐ` is `2m`, and `μH[2m]` on `ℂᵐ` is a positive finite multiple of `volume` (`TauCeti: volume_eq_smul_hausdorffMeasure`, or uniqueness of Haar measure). The exponent is `(2 * n - 2 : ℝ)`: cast lemma `2(m+1) - 2 = 2m` first.

1. `μH[d](W ∩ B(w,ρ)) ≤ μH[d](Γ(B(0,ρ))) ≤ √2^d μH[d](B(0,ρ)) =: a` (`LipschitzOnWith.hausdorffMeasure_image_le`).
2. **area_ball_le**: a maximal `ρ`-separated subset of `W ∩ B(z,R)` is finite with at most `N(n,ρ,R)` elements (disjoint balls of radius `ρ/2` in `B(z,R+ρ)`, volume), and the balls `B(w_i,ρ)` cover. So `area ≤ N a`.
3. **Transfer**: for measurable `h ≥ 0`, `∫⁻_{B(0,ρ)} h(Γ(x)) dx ≤ C ∫⁻_{W∩B(w,√2ρ)} h dμH[d]`. The inverse of `Γ` on its image, `z ↦` first coordinate of `A⁻¹(z-w)`, is `1`-Lipschitz, so `μH[d](E) ≤ μH[d](Γ(E))` for `E ⊂ B(0,ρ)`; as measures, `map Γ (vol|B(0,ρ)) ≤ C μH[d]|_{Γ(B)}`: for Borel `S`, `vol(Γ⁻¹S ∩ B) ≤ C μH[d](S ∩ Γ(B))`. Then
   `lintegral_mono'`. (`h` below is a.e. measurable: `f` is continuous on the closed set `W`; or use `lintegral` monotonicity with a measurable modification.)
4. **trace_submean**: `f∘Γ` is holomorphic on `B(0,ρ)` (locally `F∘Γ`, `F` analytic); `ψ = φ∘Γ` is `C²` and `levi ψ x v = levi φ (Γx)(DΓ v) ≤ 2 max(M,0)‖v‖²`. `weighted_submean` at `0` in `Cn m`, with a fixed smooth radial kernel `k` in `B(0,ρ)`, `0 ≤ k ≤ 1`:
   `(|f(w)|e^{-φ(w)})^p ∫k ≤ e^{2pM⁺ρ²}∫_{B(0,ρ)} (|f∘Γ|e^{-ψ})^p dx`; then 3, and `√2ρ < 1`. For `m = 0` everything is evaluation at a point.
5. **lintegral_area_le** (Cor. 6.2): `weighted_submean` in `ℂⁿ` for `F` at `z ∈ W`: `(|F z|e^{-φ z})^p ≤ C∫_{B(z,1)}(|F|e^{-φ})^p`. Integrate with respect to `area T`; Tonelli (`area T` is s-finite by 2), and `area T (B(x,1)) ≤ C`.
Details. `volume_eq_smul_hausdorffMeasure` of Tau Ceti is for `EuclideanSpace ℝ (Fin k)`: transport by an isometry `Cn m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2*m))`, or use uniqueness of Haar measure. `f` is `ContinuousOn` the closed set `W`, so `ContinuousOn.aemeasurable` applies to the restricted measure.

## Implementation notes
* No maximal separated set: `closedBall 0 R` is covered by finitely many balls of radius `ρ/2`, translated to `z`; each translate that meets `W` lies in a ball `B(w,ρ)`, `w ∈ W`.
* The graph map is used with the Lipschitz constant `2` instead of `√2` (still `2ρ < 1`), so the Levi bound is `4 max(M,0)`.
* `μH[2m]` on `ℂᵐ` is compared with `volume` by uniqueness of Haar measure; Tau Ceti's Euclidean statement is not needed.
* The sub-mean value inequality over a ball in `[0,∞]` is one lemma (`ofReal_le_lintegral_ball`), used for (8) and Corollary 6.2.

* Local finiteness of the area measure is `isLocallyFiniteMeasure_area`, used here and in M16, M18.
