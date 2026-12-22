/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Sequences.Density
public import FockHypersurfaces.Sequences.Lattice

/-!
# Theorems 3 and 4: sequences on parallel lines

See `blueprint/M20_Sequences.md`. The constants in conditions (9) and (10) of the paper are
corrected, and the conditions are uniform: see `NOTEBOOK.md`.

## Implementation notes

The supporting lemmas are in `FockHypersurfaces/Sequences/`: `Schur` (the minimum of the Levi form
over the second variable), `Slices` (the one-dimensional masses, and the norms on `Γ × ℂ` and on
the sequence as `ℓ^p` sums over the lines), `Density` (the density of `Γ × ℂ` from condition (9),
and the domination hypothesis of Theorem 2 with an average in the first variable only, from
condition (10)) and `Lattice` (the lattice counts of the counterexample). The counterexample uses
`Γ = √2 ℤ[i]`, `Λ_γ = (1/2) ℤ[i]` and the extra line through `(1 + i)/√2`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- The restriction of a `C²` weight to a line is continuous. -/
private theorem continuous_line {φ : Cn 2 → ℝ} (hφ : Continuous φ) (γ : ℂ) :
    Continuous fun x : Cn 1 ↦ φ !₂[γ, x 0] :=
  hφ.comp ((PiLp.continuous_toLp 2 _).comp (by fun_prop))

private theorem lineMass_nonneg {m M : ℝ} {φ : Cn 2 → ℝ} (hφ : IsWeight m M φ)
    (hφ2 : ContDiff ℝ 2 φ) (γ w : ℂ) (r : ℝ) : 0 ≤ lineMass φ γ w r :=
  integral_nonneg fun ζ ↦ hφ.pos.le.trans (levi_schur hφ hφ2 !₂[γ, ζ]).1.1

/-- Entire functions `g γ` on the lines `{γ} × ℂ`, `γ ∈ Γ`, define a holomorphic function on
`Γ × ℂ`. -/
private theorem isHolomorphicOn_lines {δ : ℝ} {Γ : Set ℂ} {σ : ℂ → ℂ} (hΓ : IsSeparated δ Γ)
    (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ) {g : ℂ → Cn 1 → ℂ} (hg : ∀ γ ∈ Γ, Differentiable ℂ (g γ)) :
    IsHolomorphicOn (fun x : Cn 2 ↦ σ (x 0)) fun x ↦ g (x 0) (!₂[x 1]) := by
  intro w hw
  have hwΓ : w 0 ∈ Γ := (h0 _).1 hw
  have hL : (fun x : Cn 2 ↦ (!₂[x 1] : Cn 1)) =
      (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).smulRight (EuclideanSpace.single 0 1) := by
    ext x i
    rw [Subsingleton.elim i 0]
    simp
  have hd : Differentiable ℂ fun x : Cn 2 ↦ g (w 0) (!₂[x 1]) := by
    refine (hg _ hwΓ).comp ?_
    rw [hL]
    exact ContinuousLinearMap.differentiable _
  obtain ⟨G, hG, hGe⟩ := isHolomorphicOn_of_differentiable
    (T := fun x : Cn 2 ↦ σ (x 0)) hd w hw
  refine ⟨G, hG, ?_⟩
  have hc0 : Continuous fun x : Cn 2 ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous
  filter_upwards [hGe, hc0.continuousAt.eventually (ball_mem_nhds (w 0) hΓ.1)] with x hx hx0 hxW
  have h2 : x 0 = w 0 := by
    by_contra h
    exact (hΓ.2 _ ((h0 _).1 hxW) _ hwΓ h).not_gt (mem_ball.1 hx0)
  rw [hx hxW]
  simp only [h2]

/-- **Theorem 3** (p. 104), corrected. Differences from the printed statement: `φ` is of class
`C²`; `Γ` is assumed to be separated (this does not follow from the separation of `Σ`); the `Λ_γ`
are separated and their densities are `≤ 1 - c` uniformly in `γ`, at a common scale `s`, with the
density of p. 81, `(π/2) #(Λ_γ ∩ D(w, s)) / ∫_{D(w, s)} ∂∂̄φ(γ, ·)` (with the one of p. 99, which
lacks the factor `π/2`, the statement would be false); and condition (9) has a uniform gap `c` and
the constant `1/(2r²)` instead of `1/r²`, which makes it weaker than the printed one. -/
theorem theorem3 {m M δ c r s : ℝ} {φ : Cn 2 → ℝ} (hφ : IsWeight m M φ) (hφ2 : ContDiff ℝ 2 φ)
    {Γ : Set ℂ} {Λ : ℂ → Set ℂ} (hΓ : IsSeparated δ Γ) (hΛ : ∀ γ ∈ Γ, IsSeparated δ (Λ γ))
    (hc : 0 < c) (hr : 0 < r) (hs : 0 < s)
    (hdens : ∀ γ ∈ Γ, ∀ w, Real.pi / 2 * count (Λ γ) w s ≤ (1 - c) * lineMass φ γ w s)
    (h9 : ∀ x : Cn 2, count Γ (x 0) r / (2 * r ^ 2) * (leviMatrix φ x 1 1).re ≤
      (1 - c) * (leviMatrix φ x).det.re)
    {p : ℝ≥0∞} (hp : p ≠ 0) : IsInterpolatingSeq φ p (lineSeq Γ Λ) := by
  obtain ⟨σ, hσ, h0, h1⟩ := exists_entire_zeros hΓ
  choose! τ hτd hτ0 hτ1 using fun γ (hγ : γ ∈ Γ) ↦ exists_entire_zeros (hΛ γ hγ)
  have hδ : 0 < δ / 2 := half_pos hΓ.1
  have hm : 0 < m := hφ.pos
  set c₀ := min c 1
  set c₁ := min c (1 / 2)
  have hc₀0 : 0 < c₀ := lt_min hc one_pos
  have hc₁0 : 0 < c₁ := lt_min hc one_half_pos
  obtain ⟨ρ, hρ, Hρ⟩ := exists_density_lines (M := M) hm hc₁0 (min_le_right _ _) hr
  obtain ⟨C1, H1⟩ := exists_extension 1 (m := m) (M := M) hδ hs hc₀0 hp
  obtain ⟨C2, H2⟩ := exists_extension 2 (m := m) (M := M) hδ hρ (half_pos hc₁0) hp
  obtain ⟨b, -, Hb⟩ := exists_traceNorm_lines hp
  have hT : IsDefining (fun x : Cn 2 ↦ σ (x 0)) := isDefining_coord hσ h0 h1
  have hdens2 := Hρ φ σ Γ δ hφ hφ2 hΓ hσ h0 h1 fun x ↦ by
    refine (h9 x).trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) _) ?_)
    obtain ⟨hH, hS, -⟩ := levi_schur hφ hφ2 x
    have := mul_nonneg (hm.le.trans hS) (hm.le.trans hH.1)
    rwa [div_mul_cancel₀ _ (hm.trans_le hH.1).ne'] at this
  intro a ha
  have hτT (γ) (hγ : γ ∈ Γ) : IsDefining (fun x : Cn 1 ↦ τ γ (x 0)) :=
    isDefining_coord (hτd γ hγ) (hτ0 γ hγ) (hτ1 γ hγ)
  have hseq := seqNorm_lineSeq hφ.continuous hΛ hτT hτ0 hp a
  have hext : ∀ γ ∈ Γ, ∃ G : Cn 1 → ℂ, Differentiable ℂ G ∧
      (∀ z ∈ zeroSet (fun x : Cn 1 ↦ τ γ (x 0)), G z = a !₂[γ, z 0]) ∧
      fockNorm (fun x : Cn 1 ↦ φ !₂[γ, x 0]) p G ≤
        C1 * traceNorm (fun x : Cn 1 ↦ φ !₂[γ, x 0]) p (fun x : Cn 1 ↦ τ γ (x 0))
          (fun x ↦ a !₂[γ, x 0]) := by
    intro γ hγ
    refine H1 _ _ (hφ.restrict_line hφ2 γ) (hτT γ hγ)
      (isUniformlyFlat_coord (hΛ γ hγ) (hτd γ hγ) (hτ0 γ hγ)) (fun z v ↦ ?_) _
      (isHolomorphicOn_of_isSeparated (hΛ γ hγ) (hτ0 γ hγ) _) ?_
    · rw [leviMass_log_line (hΛ γ hγ) (hτd γ hγ) (hτ0 γ hγ) (hτ1 γ hγ),
        leviMass_line hφ hφ2, ← ENNReal.ofReal_mul (sub_nonneg.2 (min_le_right _ _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : Real.pi / 2 * count (Λ γ) (z 0) s ≤ (1 - c₀) * lineMass φ γ (z 0) s :=
        (hdens γ hγ (z 0)).trans (mul_le_mul_of_nonneg_right
          (sub_le_sub_left (min_le_left _ _) _) (lineMass_nonneg hφ hφ2 _ _ _))
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖v‖)
      linear_combination h3
    · refine lt_of_le_of_lt ?_ ha
      rw [hseq]
      exact le_lpSum hp (fun γ : Γ ↦ traceNorm (fun x : Cn 1 ↦ φ !₂[(γ : ℂ), x 0]) p
        (fun x : Cn 1 ↦ τ γ (x 0)) (fun x ↦ a !₂[(γ : ℂ), x 0])) ⟨γ, hγ⟩
  choose! g hgd hga hgn using hext
  set f : Cn 2 → ℂ := fun x ↦ g (x 0) (!₂[x 1]) with hf
  have hline (γ : ℂ) : (fun x : Cn 1 ↦ f !₂[γ, x 0]) = g γ := by
    ext y
    have : (!₂[y 0] : Cn 1) = y := by
      ext i
      rw [Subsingleton.elim i 0]
      rfl
    simp [hf, this]
  have hfh : IsHolomorphicOn (fun x : Cn 2 ↦ σ (x 0)) f := isHolomorphicOn_lines hΓ h0 hgd
  have htr : traceNorm φ p (fun x : Cn 2 ↦ σ (x 0)) f < ⊤ := by
    rw [Hb φ σ Γ hφ.continuous hT h0 hΓ.countable f hfh fun γ hγ ↦ by
      rw [hline]
      exact (hgd γ hγ).continuous]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_of_le_of_lt (lpSum_le_mul hp (K := C1)
      (g := fun γ : Γ ↦ traceNorm (fun x : Cn 1 ↦ φ !₂[(γ : ℂ), x 0]) p
        (fun x : Cn 1 ↦ τ γ (x 0)) (fun x ↦ a !₂[(γ : ℂ), x 0])) fun γ ↦ ?_) ?_)
    · rw [hline]
      exact hgn γ γ.property
    · rw [← hseq]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top ha
  obtain ⟨F, hF, hFf, hFn⟩ := H2 φ _ hφ hT (isUniformlyFlat_coord hΓ hσ h0) hdens2 f hfh htr
  refine ⟨F, ⟨hF, hFn.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top htr)⟩, fun x hx ↦ ?_⟩
  rw [hFf x ((h0 _).2 hx.1), hf]
  have h2 := hga (x 0) hx.1 (!₂[x 1]) ((hτ0 _ hx.1 _).2 hx.2)
  refine h2.trans (congrArg a ?_)
  ext i
  fin_cases i <;> rfl

/-- **Theorem 4** (p. 105), corrected as Theorem 3. -/
theorem theorem4 {m M δ c r s : ℝ} {φ : Cn 2 → ℝ} (hφ : IsWeight m M φ) (hφ2 : ContDiff ℝ 2 φ)
    {Γ : Set ℂ} {Λ : ℂ → Set ℂ} (hΓ : IsSeparated δ Γ) (hΛ : ∀ γ ∈ Γ, IsSeparated δ (Λ γ))
    (hc : 0 < c) (hr : 0 < r) (hs : 0 < s)
    (hdens : ∀ γ ∈ Γ, ∀ w, (1 + c) * lineMass φ γ w s ≤ Real.pi / 2 * count (Λ γ) w s)
    (h10 : ∀ x : Cn 2, (1 + c) * (leviMatrix φ x).det.re ≤
      count Γ (x 0) r / (2 * r ^ 2) * (leviMatrix φ x 1 1).re)
    {p : ℝ≥0∞} (hp : p ≠ 0) : IsSamplingSeq φ p (lineSeq Γ Λ) := by
  obtain ⟨σ, hσ, h0, h1⟩ := exists_entire_zeros hΓ
  choose! τ hτd hτ0 hτ1 using fun γ (hγ : γ ∈ Γ) ↦ exists_entire_zeros (hΛ γ hγ)
  have hδ : 0 < δ / 2 := half_pos hΓ.1
  have hm : 0 < m := hφ.pos
  have hM : 0 ≤ M := by
    have h := (levi_schur hφ hφ2 0).1
    exact hm.le.trans (h.1.trans h.2)
  obtain ⟨c', C, ρ, hc', Hdom⟩ := exists_isDominating_lines hm hM hc hr
  obtain ⟨K1, H1⟩ := exists_sampling_constant 1 (m := m) (M := M) hδ hs hc hp
  obtain ⟨K2, H2⟩ := sampling_of_isDominating 2 (m := m) (M := M) (C := C) (ρ := ρ) hδ hc' hp
  obtain ⟨b, hb, Hb⟩ := exists_traceNorm_lines hp
  have hT : IsDefining (fun x : Cn 2 ↦ σ (x 0)) := isDefining_coord hσ h0 h1
  obtain ⟨Λ', μ, hdom⟩ := Hdom φ σ Γ δ hφ hφ2 hΓ hσ h0 h1 h10
  have hτT (γ) (hγ : γ ∈ Γ) : IsDefining (fun x : Cn 1 ↦ τ γ (x 0)) :=
    isDefining_coord (hτd γ hγ) (hτ0 γ hγ) (hτ1 γ hγ)
  refine ⟨max (K2 * b * K1) (K1 * b⁻¹ * K2), fun F hF ↦ ?_⟩
  obtain ⟨hlow, hup⟩ :=
    H2 φ Λ' _ μ hφ hT (isUniformlyFlat_coord hΓ hσ h0) hdom F hF
  set N : Γ → ℝ≥0∞ := fun γ ↦ fockNorm (fun x : Cn 1 ↦ φ !₂[(γ : ℂ), x 0]) p
    (fun x ↦ F !₂[(γ : ℂ), x 0])
  set t : Γ → ℝ≥0∞ := fun γ ↦ traceNorm (fun x : Cn 1 ↦ φ !₂[(γ : ℂ), x 0]) p
    (fun x : Cn 1 ↦ τ γ (x 0)) (fun x ↦ F !₂[(γ : ℂ), x 0])
  have hseq : seqNorm φ p (lineSeq Γ Λ) F = lpSum p t :=
    seqNorm_lineSeq hφ.continuous hΛ hτT hτ0 hp F
  have hFline (γ : ℂ) : Differentiable ℂ fun x : Cn 1 ↦ F !₂[γ, x 0] := by
    have h2 : (fun x : Cn 1 ↦ (!₂[γ, x 0] : Cn 2)) = fun x ↦ EuclideanSpace.single 0 γ +
        (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) x := by
      ext x i
      fin_cases i <;> simp
    refine hF.1.comp ?_
    rw [h2]
    exact (ContinuousLinearMap.differentiable _).const_add _
  have htr : traceNorm φ p (fun x : Cn 2 ↦ σ (x 0)) F = b * lpSum p N :=
    Hb φ σ Γ hφ.continuous hT h0 hΓ.countable F (isHolomorphicOn_of_differentiable hF.1)
      fun γ _ ↦ (hFline γ).continuous
  have hNfin : lpSum p N < ⊤ := by
    have h2 : (b : ℝ≥0∞) * lpSum p N < ⊤ :=
      htr ▸ hup.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hF.2)
    exact ENNReal.lt_top_of_mul_ne_top_right h2.ne (ENNReal.coe_ne_zero.2 hb.ne')
  have h1D (γ : Γ) : N γ ≤ K1 * t γ ∧ t γ ≤ K1 * N γ := by
    have hγ := γ.property
    refine H1 _ _ (hφ.restrict_line hφ2 γ) (hτT γ hγ)
      (isUniformlyFlat_coord (hΛ γ hγ) (hτd γ hγ) (hτ0 γ hγ)) (fun z ↦ ?_) _
      ⟨hFline γ, (le_lpSum hp N γ).trans_lt hNfin⟩
    refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
    rw [leviMass_log_line (hΛ γ hγ) (hτd γ hγ) (hτ0 γ hγ) (hτ1 γ hγ),
      leviMass_line hφ hφ2, ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 + c)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [PiLp.norm_single, norm_one, one_pow, one_mul, mul_one]
    exact hdens γ hγ (z 0)
  have hbb : (b⁻¹ : ℝ≥0) * (b : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_mul, inv_mul_cancel₀ hb.ne', ENNReal.coe_one]
  constructor
  · calc fockNorm φ p F ≤ K2 * (b * lpSum p N) := htr ▸ hlow
      _ ≤ K2 * (b * (K1 * lpSum p t)) := mul_le_mul_right
          (mul_le_mul_right (lpSum_le_mul hp fun γ ↦ (h1D γ).1) _) _
      _ = (K2 * b * K1 : ℝ≥0) * seqNorm φ p (lineSeq Γ Λ) F := by
        rw [hseq]
        push_cast
        ring
      _ ≤ _ := mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_left _ _)) _
  · calc seqNorm φ p (lineSeq Γ Λ) F ≤ K1 * lpSum p N :=
          hseq ▸ lpSum_le_mul hp fun γ ↦ (h1D γ).2
      _ = K1 * ((b⁻¹ : ℝ≥0) * (b * lpSum p N)) := by rw [← mul_assoc _ (b : ℝ≥0∞), hbb, one_mul]
      _ ≤ K1 * ((b⁻¹ : ℝ≥0) * (K2 * fockNorm φ p F)) :=
        mul_le_mul_right (mul_le_mul_right (htr ▸ hup) _) _
      _ = (K1 * b⁻¹ * K2 : ℝ≥0) * fockNorm φ p F := by
        push_cast
        ring
      _ ≤ _ := mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_right _ _)) _

/-! ### The counterexample to the printed constant -/

private theorem leviMatrix_norm_sq (z : Cn 2) : leviMatrix (fun x : Cn 2 ↦ ‖x‖ ^ 2) z = 1 := by
  have hess (v w : Cn 2) :
      fderiv ℝ (fderiv ℝ (fun x : Cn 2 ↦ ‖x‖ ^ 2)) z v w = 2 * inner ℝ v w := by
    have h : fderiv ℝ (fun x : Cn 2 ↦ ‖x‖ ^ 2) = fun x ↦ (2 : ℝ) • innerSL ℝ x := by
      ext x w
      rw [(hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]
      simp
    have h2 : fderiv ℝ (fun x : Cn 2 ↦ (2 : ℝ) • innerSL ℝ x) z =
        (2 : ℝ) • (innerSL ℝ : Cn 2 →L[ℝ] _) :=
      ((2 : ℝ) • (innerSL ℝ : Cn 2 →L[ℝ] (Cn 2 →L[ℝ] ℝ))).hasFDerivAt.fderiv
    rw [h, h2]
    rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leviMatrix, hess, PiLp.inner_apply, Complex.inner, norm_smul] <;> norm_num

private theorem lineMass_norm_sq (γ w : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    lineMass (fun x ↦ ‖x‖ ^ 2) γ w r = Real.pi * r ^ 2 := by
  simp [lineMass, leviMatrix_norm_sq, Measure.real, Complex.volume_ball, hr, mul_comm]

private theorem isWeight_norm_sq : IsWeight 1 1 (fun x : Cn 2 ↦ ‖x‖ ^ 2) := by
  have h : ContDiff ℝ 2 fun x : Cn 2 ↦ ‖x‖ ^ 2 := contDiff_id.norm_sq ℂ
  refine (isWeight_iff_of_contDiff h).2 ⟨one_pos, fun z v ↦ ?_⟩
  have h2 := levi_norm_sub_sq 0 z v
  simp only [sub_zero] at h2
  simp [h2]

/-- The point `(1 + i)/√2`, at distance `1` from the lattice `√2 ℤ[i]`. -/
private def deepHole : ℂ := ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩

private theorem one_le_dist_deepHole : ∀ γ ∈ lattice (Real.sqrt 2), 1 ≤ dist deepHole γ := by
  rintro γ ⟨⟨k, l⟩, rfl⟩
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have key (j : ℤ) : 1 / 2 ≤ (Real.sqrt 2 / 2 - Real.sqrt 2 * j) ^ 2 := by
    have h3 : (1 : ℤ) ≤ (1 - 2 * j) ^ 2 := by
      have : (1 - 2 * j) ≠ 0 := by lia
      have := Int.one_le_abs this
      rw [← sq_abs]
      exact one_le_pow₀ this
    have h4 : (1 : ℝ) ≤ (1 - 2 * j) ^ 2 := by exact_mod_cast h3
    have h5 : (Real.sqrt 2 / 2 - Real.sqrt 2 * j) ^ 2 = (1 - 2 * (j : ℝ)) ^ 2 / 2 := by
      linear_combination (1 - 2 * (j : ℝ)) ^ 2 / 4 * h2
    rw [h5]
    linarith
  have h6 : 1 ≤ dist deepHole ⟨Real.sqrt 2 * k, Real.sqrt 2 * l⟩ ^ 2 := by
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    simp only [deepHole, sub_re, sub_im, ← sq]
    linarith [key k, key l]
  exact (one_le_sq_iff₀ dist_nonneg).1 h6

/-- A family with at most one nonzero term has `ℓ^p` norm at most this term. -/
private theorem lpSum_le_of_eq_zero {ι : Type*} {p : ℝ≥0∞} (hp : p ≠ 0) (g : ι → ℝ≥0∞) (i₀ : ι)
    (h : ∀ i, i ≠ i₀ → g i = 0) : lpSum p g ≤ g i₀ := by
  unfold lpSum
  split_ifs with hp'
  · refine iSup_le fun i ↦ ?_
    rcases eq_or_ne i i₀ with rfl | hi
    · exact le_rfl
    · rw [h i hi]
      exact bot_le
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  rw [tsum_eq_single i₀ fun i hi ↦ by rw [h i hi, ENNReal.zero_rpow_of_pos hq0], one_div,
    ENNReal.rpow_rpow_inv hq0.ne']

/-- Constants belong to the Fock space of the Gaussian weight on every line. -/
private theorem fockNorm_one_line_lt_top (γ : ℂ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    fockNorm (fun x : Cn 1 ↦ ‖(!₂[γ, x 0] : Cn 2)‖ ^ 2) p (fun _ ↦ 1) < ⊤ := by
  have hn (x : Cn 1) : ‖(!₂[γ, x 0] : Cn 2)‖ ^ 2 = ‖γ‖ ^ 2 + ‖x‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  have hc : Continuous fun x : Cn 1 ↦ ‖(!₂[γ, x 0] : Cn 2)‖ ^ 2 :=
    continuous_line (φ := fun x : Cn 2 ↦ ‖x‖ ^ 2) (by fun_prop) γ
  by_cases hp' : p = ⊤
  · rw [fockNorm, ite_eq_left hp']
    refine lt_of_le_of_lt (iSup_le fun x ↦ ?_) ENNReal.one_lt_top
    rw [norm_one, one_mul, ENNReal.ofReal_le_one, Real.exp_le_one_iff]
    exact neg_nonpos.2 (sq_nonneg _)
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hg : Integrable (fun x : Cn 1 ↦ Real.exp (-p.toReal * ‖x‖ ^ 2)) := by
    have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Cn 1)
      (b := (p.toReal : ℂ)) (by rw [ofReal_re]; exact hq0) 0 0).norm
    refine this.congr (ae_of_all _ fun z ↦ ?_)
    simp only [inner_zero_left, ofReal_zero, mul_zero, add_zero, Complex.norm_exp]
    congr 1
    rw [← ofReal_pow, ← ofReal_neg, ← ofReal_mul, ofReal_re]
  refine (ENNReal.rpow_lt_top_iff_of_pos hq0).1 ?_
  rw [fockNorm_rpow hp hp' continuous_const hc]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_) hg.lintegral_lt_top
  rw [norm_one, one_mul, ← Real.exp_mul, Real.exp_le_exp, hn]
  nlinarith [mul_nonneg hq0.le (sq_nonneg ‖γ‖)]

/-- A continuous function which does not vanish identically has a nonzero Fock norm. -/
private theorem fockNorm_ne_zero {φ : Cn 2 → ℝ} {F : Cn 2 → ℂ} (hφ : Continuous φ)
    (hF : Continuous F) {p : ℝ≥0∞} (hp : p ≠ 0) {x : Cn 2} (hx : F x ≠ 0) :
    fockNorm φ p F ≠ 0 := by
  have hpos : 0 < ‖F x‖ * Real.exp (-φ x) := mul_pos (norm_pos_iff.2 hx) (Real.exp_pos _)
  intro h
  by_cases hp' : p = ⊤
  · rw [fockNorm, ite_eq_left hp', ENNReal.iSup_eq_zero] at h
    exact (ENNReal.ofReal_pos.2 hpos).ne' (h x)
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have h2 := fockNorm_rpow hp hp' hF hφ
  have hc : Continuous fun z ↦ ENNReal.ofReal ((‖F z‖ * Real.exp (-φ z)) ^ p.toReal) :=
    ENNReal.continuous_ofReal.comp
      ((hF.norm.mul (Real.continuous_exp.comp hφ.neg)).rpow_const fun _ ↦ Or.inr hq0.le)
  rw [h, ENNReal.zero_rpow_of_pos hq0, eq_comm, lintegral_eq_zero_iff hc.measurable] at h2
  have h3 : ENNReal.ofReal ((‖F x‖ * Real.exp (-φ x)) ^ p.toReal) = 0 :=
    congrFun ((hc.ae_eq_iff_eq volume continuous_const).1 h2) x
  rw [ENNReal.ofReal_eq_zero] at h3
  exact h3.not_gt (Real.rpow_pos_of_pos hpos _)

/-- The sequence of the counterexample is not a sampling sequence: it misses a whole line while the
density of the remaining family of lines is still small. -/
private theorem not_isSamplingSeq_lattice {p : ℝ≥0∞} (hp : p ≠ 0) :
    ¬ IsSamplingSeq (fun x : Cn 2 ↦ ‖x‖ ^ 2) p
      (lineSeq (lattice (Real.sqrt 2)) fun _ ↦ lattice (1 / 2)) := by
  rintro ⟨C, hC⟩
  set φ : Cn 2 → ℝ := fun x ↦ ‖x‖ ^ 2 with hφd
  have hφ : IsWeight 1 1 φ := isWeight_norm_sq
  have hφ2 : ContDiff ℝ 2 φ := contDiff_id.norm_sq ℂ
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 one_le_two
  have hs2' : Real.sqrt 2 ≤ 1415 / 1000 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hs0 : 0 < Real.sqrt 2 := one_pos.trans_le hs2
  have hhole : deepHole ∉ lattice (Real.sqrt 2) := fun h ↦ by
    have := one_le_dist_deepHole _ h
    rw [dist_self] at this
    linarith
  set Γ' : Set ℂ := insert deepHole (lattice (Real.sqrt 2))
  have hΓ' : IsSeparated (1 / 2) Γ' := by
    refine ⟨by norm_num, fun a ha b hb hab ↦ ?_⟩
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact le_trans (by norm_num) (one_le_dist_deepHole b hb)
    · rw [dist_comm]
      exact le_trans (by norm_num) (one_le_dist_deepHole a ha)
    · exact le_trans (by linarith) (dist_le_of_mem_lattice hs0 a ha b hb hab)
  obtain ⟨σ, hσ, h0, h1⟩ := exists_entire_zeros hΓ'
  have hT : IsDefining (fun x : Cn 2 ↦ σ (x 0)) := isDefining_coord hσ h0 h1
  have hcount (w : ℂ) : count Γ' w 40 ≤ 2880 := by
    have h2 := ncard_lattice_le hs0 (by norm_num : (0 : ℝ) ≤ 40) w
    rw [Real.sq_sqrt zero_le_two] at h2
    have h3 : (Γ' ∩ ball w 40).ncard ≤ (lattice (Real.sqrt 2) ∩ ball w 40).ncard + 1 := by
      refine le_trans (ncard_le_ncard ?_ ((finite_lattice_inter_ball hs0 w 40).insert deepHole))
        (ncard_insert_le _ _)
      rintro a ⟨rfl | ha, hb⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨ha, hb⟩
    have h4 : count Γ' w 40 ≤ (lattice (Real.sqrt 2) ∩ ball w 40).ncard + 1 := by
      rw [count]
      exact_mod_cast h3
    have h5 : Real.pi * (40 + Real.sqrt 2) ^ 2 ≤ 3.15 * (41.415 : ℝ) ^ 2 :=
      mul_le_mul Real.pi_lt_d2.le (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        (by positivity) (by norm_num)
    norm_num at h5
    linarith
  obtain ⟨ρ, hρ, Hρ⟩ := exists_density_lines (m := 1) (M := 1) (c := 1 / 10) (r := 40) one_pos
    (by norm_num) (by norm_num) (by norm_num)
  have hdens := Hρ φ σ Γ' (1 / 2) hφ hφ2 hΓ' hσ h0 h1 fun x ↦ by
    rw [hφd, leviMatrix_norm_sq]
    simp only [Matrix.one_apply_eq, one_re, mul_one, Matrix.det_one]
    have := hcount (x 0)
    linarith
  obtain ⟨C2, H2⟩ := exists_extension 2 (m := 1) (M := 1) (ε := 1 / 2 / 2) (r := ρ)
    (c := 1 / 10 / 2) (by norm_num) hρ (by norm_num) hp
  obtain ⟨b, -, Hb⟩ := exists_traceNorm_lines hp
  classical
  set f : Cn 2 → ℂ := fun x ↦ if x 0 = deepHole then 1 else 0 with hf
  have hfh : IsHolomorphicOn (fun x : Cn 2 ↦ σ (x 0)) f := by
    intro w hw
    refine ⟨fun _ ↦ f w, analyticAt_const, ?_⟩
    have hc0 : Continuous fun x : Cn 2 ↦ x 0 :=
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous
    filter_upwards [hc0.continuousAt.eventually (ball_mem_nhds (w 0) hΓ'.1)] with x hx hxW
    have h2 : x 0 = w 0 := by
      by_contra h
      exact (hΓ'.2 _ ((h0 _).1 hxW) _ ((h0 _).1 hw) h).not_gt (mem_ball.1 hx)
    simp only [hf, h2]
  have hline (γ : ℂ) : (fun x : Cn 1 ↦ f !₂[γ, x 0]) =
      fun _ ↦ if γ = deepHole then 1 else 0 := by
    ext y
    by_cases h : γ = deepHole <;> simp [hf, h]
  have htr : traceNorm φ p (fun x : Cn 2 ↦ σ (x 0)) f < ⊤ := by
    rw [Hb φ σ Γ' hφ.continuous hT h0 hΓ'.countable f hfh fun γ _ ↦ by
      rw [hline]
      exact continuous_const]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_of_le_of_lt
      (lpSum_le_of_eq_zero hp _ ⟨deepHole, mem_insert _ _⟩ fun γ hγ ↦ ?_) ?_)
    · have h2 : (γ : ℂ) ≠ deepHole := fun h ↦ hγ (Subtype.ext h)
      rw [hline, ite_eq_right h2]
      simp [fockNorm]
    · rw [hline, ite_eq_left rfl]
      exact fockNorm_one_line_lt_top _ hp
  obtain ⟨F, hF, hFf, hFn⟩ := H2 φ _ hφ hT (isUniformlyFlat_coord hΓ' hσ h0) hdens f hfh htr
  have hFm : MemFock φ p F := ⟨hF, hFn.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top htr)⟩
  have hseq : seqNorm φ p (lineSeq (lattice (Real.sqrt 2)) fun _ ↦ lattice (1 / 2)) F = 0 := by
    have hF0 (s) (hs : s ∈ lineSeq (lattice (Real.sqrt 2)) fun _ ↦ lattice (1 / 2)) :
        F s = 0 := by
      rw [hFf s ((h0 _).2 (mem_insert_of_mem _ hs.1))]
      exact ite_eq_right fun h : s 0 = deepHole ↦ hhole (h ▸ hs.1)
    rw [seqNorm]
    split_ifs with hp'
    · refine le_antisymm (iSup₂_le fun s hs ↦ ?_) bot_le
      simp [hF0 s hs]
    have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
    rw [tsum_eq_zero_iff.2 fun s ↦ ?_, ENNReal.zero_rpow_of_pos (one_div_pos.2 hq0)]
    rw [hF0 s s.property, norm_zero, zero_mul, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos hq0]
  have h2 := (hC F hFm).1
  rw [hseq, mul_zero, nonpos_iff_eq_zero] at h2
  refine fockNorm_ne_zero hφ.continuous hF.continuous hp (x := !₂[deepHole, 0]) ?_ h2
  rw [hFf _ ((h0 _).2 (mem_insert _ _))]
  simp [hf]

/-- Condition (10) with the constant printed in the paper, `#(Γ ∩ D(z, r)) / r²` in place of
`#(Γ ∩ D(z, r)) / (2 r²)`, is not sufficient, for any `p`, even for `φ(z, w) = |z|² + |w|²`, with a
uniform gap in all hypotheses, and with either normalisation of the density of the `Λ_γ`. -/
theorem theorem4_printed_constant_false :
    ∃ (δ c r s : ℝ) (Γ : Set ℂ) (Λ : ℂ → Set ℂ), 0 < c ∧ 0 < r ∧ 0 < s ∧ IsSeparated δ Γ ∧
      (∀ γ ∈ Γ, IsSeparated δ (Λ γ)) ∧
      (∀ γ ∈ Γ, ∀ w, (1 + c) * lineMass (fun x ↦ ‖x‖ ^ 2) γ w s ≤ count (Λ γ) w s) ∧
      (∀ x : Cn 2, (1 + c) * (leviMatrix (fun x : Cn 2 ↦ ‖x‖ ^ 2) x).det.re ≤
        count Γ (x 0) r / r ^ 2 * (leviMatrix (fun x : Cn 2 ↦ ‖x‖ ^ 2) x 1 1).re) ∧
      ∀ p : ℝ≥0∞, p ≠ 0 → ¬ IsSamplingSeq (fun x : Cn 2 ↦ ‖x‖ ^ 2) p (lineSeq Γ Λ) := by
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 one_le_two
  have hs2' : Real.sqrt 2 ≤ 1415 / 1000 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hs0 : 0 < Real.sqrt 2 := one_pos.trans_le hs2
  refine ⟨1 / 2, 1 / 10, 10, 10, lattice (Real.sqrt 2), fun _ ↦ lattice (1 / 2), by norm_num,
    by norm_num, by norm_num, ?_, fun γ _ ↦ ?_, fun γ _ w ↦ ?_, fun x ↦ ?_,
    fun p hp ↦ not_isSamplingSeq_lattice hp⟩
  · exact ⟨by norm_num, fun a ha b hb hab ↦
      le_trans (by linarith) (dist_le_of_mem_lattice hs0 a ha b hb hab)⟩
  · exact isSeparated_lattice (by norm_num)
  · rw [lineMass_norm_sq γ w (by norm_num), count]
    have h := le_ncard_lattice (a := 1 / 2) (r := 10) (by norm_num) (by norm_num) w
    have hπ := Real.pi_pos
    linarith
  · rw [leviMatrix_norm_sq]
    simp only [Matrix.det_one, one_re, mul_one, Matrix.one_apply_eq, count]
    have h := le_ncard_lattice (a := Real.sqrt 2) (r := 10) hs0 (by linarith) (x 0)
    rw [Real.sq_sqrt zero_le_two] at h
    have h2 : 3.14 * (8.585 : ℝ) ^ 2 ≤ Real.pi * (10 - Real.sqrt 2) ^ 2 :=
      mul_le_mul Real.pi_gt_d2.le (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
        (by positivity) Real.pi_pos.le
    norm_num at h2
    linarith

end FH
