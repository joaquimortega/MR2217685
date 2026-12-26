/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Omitted.ProductNorms

/-!
# The Claim of p. 104: sampling for products of sequences

See `blueprint/M21_Omitted.md`, part D. The proof does not use the density theorems.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace FH

variable {m M δ : ℝ} {φ₁ φ₂ : Cn 1 → ℝ} {Γ₁ Γ₂ : Set ℂ} {p : ℝ≥0∞}

private lemma traceNorm_one_lt_top (hφ : Continuous φ₁) (hT : IsDefining fun x : Cn 1 ↦ x 0)
    (hf : IsHolomorphicOn (fun x : Cn 1 ↦ x 0) fun _ ↦ 1) (hp : p ≠ 0) :
    traceNorm φ₁ p (fun x : Cn 1 ↦ x 0) (fun _ ↦ 1) < ⊤ := by
  rcases eq_or_ne p ⊤ with rfl | hp'
  · rw [traceNorm_top]
    refine lt_of_le_of_lt (iSup₂_le fun x hx ↦ ?_)
      (ENNReal.ofReal_lt_top (r := Real.exp (-φ₁ !₂[0])))
    have h : x = !₂[0] := by
      ext i
      rw [Subsingleton.elim i 0]
      simpa [zeroSet] using hx
    simp [h]
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  refine (ENNReal.rpow_lt_top_iff_of_pos hq0).1 ?_
  rw [traceNorm_rpow hp hp' hT hf hφ,
    lintegral_area_one (σ := fun z ↦ z) (Γ := {0}) (fun _ ↦ Iff.rfl)
    (countable_singleton _), tsum_singleton (0 : ℂ) fun z ↦
      ENNReal.ofReal ((‖(1 : ℂ)‖ * Real.exp (-φ₁ !₂[z])) ^ p.toReal)]
  exact ENNReal.ofReal_lt_top

private lemma volume_ball_cn_one (z : Cn 1) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball z r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have h : (fun ζ : ℂ ↦ (!₂[ζ] : Cn 1)) ⁻¹' ball z r = ball (z 0) r := by
    ext ζ
    simp [EuclideanSpace.dist_eq, Real.sqrt_sq dist_nonneg]
  rw [← measurePreserving_cn_one.measure_preimage measurableSet_ball.nullMeasurableSet, h,
    Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr, mul_comm,
    ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

/-- The density of one point is small at a large scale. -/
private lemma leviMass_log_point_le (h : IsWeight m M φ₁) (z v : Cn 1) :
    leviMass (fun x : Cn 1 ↦ Real.log ‖x 0‖) z (√m⁻¹) v ≤
      ENNReal.ofReal (1 - 1 / 2) * leviMass φ₁ z (√m⁻¹) v := by
  have hm := h.pos
  have hsep : IsSeparated 1 ({0} : Set ℂ) :=
    ⟨one_pos, fun a ha b hb hab ↦ absurd (ha.trans hb.symm) hab⟩
  have h1 := leviMass_log_line (σ := id) hsep differentiable_id (fun _ ↦ Iff.rfl)
    (fun _ _ ↦ by simp) z v (√m⁻¹)
  have hc : count {0} (z 0) (√m⁻¹) ≤ 1 := by
    have h2 := ncard_le_ncard (inter_subset_left (s := {(0 : ℂ)}) (t := ball (z 0) (√m⁻¹)))
    rw [ncard_singleton] at h2
    rw [count]
    exact_mod_cast h2
  refine h1.trans_le (le_trans ?_
    (mul_le_mul_right (h.leviMass_mem z v (√m⁻¹)).1 _))
  rw [volume_ball_cn_one z (Real.sqrt_nonneg _), Real.sq_sqrt (inv_nonneg.2 hm.le),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_of_le_one_right (by positivity) hc).trans_eq ?_
  field_simp
  ring

/-- `BF^p_φ` in one variable is not zero. -/
private lemma exists_memFock_ne_zero (h : IsWeight m M φ₁) (hp : p ≠ 0) :
    ∃ f : Cn 1 → ℂ, MemFock φ₁ p f ∧ fockNorm φ₁ p f ≠ 0 := by
  have hsep : IsSeparated 1 ({0} : Set ℂ) :=
    ⟨one_pos, fun a ha b hb hab ↦ absurd (ha.trans hb.symm) hab⟩
  have hT : IsDefining fun x : Cn 1 ↦ x 0 :=
    isDefining_coord (σ := id) (Γ := {0}) differentiable_id (fun _ ↦ Iff.rfl) fun _ _ ↦ by simp
  have hW : IsUniformlyFlat (1 / 2) fun x : Cn 1 ↦ x 0 :=
    isUniformlyFlat_coord (σ := id) hsep differentiable_id fun _ ↦ Iff.rfl
  obtain ⟨C, hC⟩ := exists_extension 1 (m := m) (M := M) (ε := 1 / 2) (r := √m⁻¹) (c := 1 / 2)
    (by norm_num) (Real.sqrt_pos.2 (inv_pos.2 h.pos)) (by norm_num) hp
  have hf : IsHolomorphicOn (fun x : Cn 1 ↦ x 0) fun _ ↦ 1 :=
    isHolomorphicOn_of_differentiable (differentiable_const 1)
  have htr : traceNorm φ₁ p (fun x : Cn 1 ↦ x 0) (fun _ ↦ 1) < ⊤ :=
    traceNorm_one_lt_top h.continuous hT hf hp
  obtain ⟨F, hF, h1, h2⟩ := hC φ₁ _ h hT hW (leviMass_log_point_le h) _ hf htr
  have hFm : MemFock φ₁ p F :=
    ⟨hF, h2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top htr)⟩
  refine ⟨F, hFm, fun h0 ↦ ?_⟩
  obtain ⟨D, hD⟩ := exists_weightedAbs_le_fockNorm h hp
  have h3 := hD F hF 0
  have h4 : F (!₂[0]) = 1 := h1 _ (by simp [zeroSet])
  rw [h0, mul_zero, nonpos_iff_eq_zero, weightedAbs, h4, norm_one, one_mul,
    ENNReal.ofReal_eq_zero] at h3
  exact h3.not_gt (Real.exp_pos _)

private lemma weightedAbs_const_mul (φ : Cn 1 → ℝ) (c : ℂ) (f : Cn 1 → ℂ) (z : ℂ) :
    weightedAbs φ (fun x ↦ c * f x) z = ‖c‖ₑ * weightedAbs φ f z := by
  rw [weightedAbs, weightedAbs, norm_mul, mul_assoc, ENNReal.ofReal_mul (norm_nonneg _),
    ofReal_norm]

private lemma sliceFst_tensor (f g : Cn 1 → ℂ) (w : ℂ) :
    sliceFst (fun x : Cn 2 ↦ f (!₂[x 0]) * g (!₂[x 1])) w = fun x ↦ g (!₂[w]) * f x := by
  funext x
  have h : (!₂[x 0] : Cn 1) = x := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  simp [sliceFst, cnPair, h, mul_comm]

/-- The norms of `f ⊗ g` are the products of the norms. -/
private lemma norms_tensor (hp : p ≠ 0) (h₁ : Continuous φ₁) (h₂ : Continuous φ₂)
    {f g : Cn 1 → ℂ} (hf : MemFock φ₁ p f) (hg : Differentiable ℂ g) (Γ₁ Γ₂ : Set ℂ) :
    fockNorm (sumWeight φ₁ φ₂) p (fun x ↦ f (!₂[x 0]) * g (!₂[x 1])) =
        fockNorm φ₁ p f * fockNorm φ₂ p g ∧
      seqNorm (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂) (fun x ↦ f (!₂[x 0]) * g (!₂[x 1])) =
        seqNorm φ₁ p (lineSet Γ₁) f * seqNorm φ₂ p (lineSet Γ₂) g := by
  have hcomm (N : ℝ≥0∞) (w : ℂ) :
      expWeight φ₂ w * (‖g (!₂[w])‖ₑ * N) = N * weightedAbs φ₂ g w := by
    rw [weightedAbs, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, expWeight]
    ring
  constructor
  · rw [(fockNorm_sumWeight hp h₁ h₂ (differentiable_tensor hf.1 hg).continuous).1,
      fockNorm_eq_lpInt hp h₂ hg.continuous, ← lpInt_const_mul hp hf.2.ne]
    refine congrArg _ (funext fun w ↦ ?_)
    rw [sliceFst_tensor, ← hcomm, fockNorm_eq_lpInt hp h₁ hf.1.continuous,
      fockNorm_eq_lpInt (f := fun x ↦ g (!₂[w]) * f x) hp h₁ (continuous_const.mul hf.1.continuous),
      ← lpInt_const_mul hp eNorm_ne_top]
    exact congrArg _ (congrArg _ (funext (weightedAbs_const_mul _ _ _)))
  · rw [(seqNorm_sumWeight hp φ₁ φ₂ Γ₁ Γ₂ _).2, seqNorm_lineSet φ₂, ← lpSum_const_mul hp]
    refine congrArg _ (funext fun w ↦ ?_)
    rw [sliceFst_tensor, ← hcomm, seqNorm_lineSet, seqNorm_lineSet]
    congr 1
    rw [← lpSum_const_mul hp]
    exact congrArg _ (funext fun γ ↦ weightedAbs_const_mul _ _ _ _)

/-- Comparison of two families of norms from the comparison of their products with constants. -/
private lemma exists_factor_constant {ι : Type*} (K : ℝ≥0) {B b : ℝ≥0∞} (hB : B ≠ 0)
    (hB' : B ≠ ⊤) (hb : b ≠ 0) (hb' : b ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ N s : ι → ℝ≥0∞, ∀ i, N i * B ≤ K * (s i * b) → s i * b ≤ K * (N i * B) →
      N i ≤ C * s i ∧ s i ≤ C * N i := by
  have key {B b : ℝ≥0∞} (hB : B ≠ 0) (hB' : B ≠ ⊤) (hb' : b ≠ ⊤) (x y : ℝ≥0∞)
      (h : x * B ≤ K * (y * b)) : x ≤ (K * b / B).toNNReal * y := by
    rw [ENNReal.coe_toNNReal (ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hb') hB),
      ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (.inl hB) (.inl hB')]
    exact h.trans_eq (by ring)
  refine ⟨max (K * b / B).toNNReal (K * B / b).toNNReal, fun N s i h1 h2 ↦ ⟨?_, ?_⟩⟩
  · exact (key hB hB' hb' _ _ h1).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_left _ _)) _)
  · exact (key hb hb' hB' _ _ h2).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_right _ _)) _)

/-- If `Γ₁` and `Γ₂` are sampling, then so is `Γ₁ × Γ₂`. -/
private lemma isSamplingSeq_prod (h₁ : IsWeight m M φ₁) (h₂ : IsWeight m M φ₂)
    (hΓ₁ : Γ₁.Countable) (hp : p ≠ 0) (hs₁ : IsSamplingSeq φ₁ p (lineSet Γ₁))
    (hs₂ : IsSamplingSeq φ₂ p (lineSet Γ₂)) :
    IsSamplingSeq (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂) := by
  obtain ⟨K₁, hK₁⟩ := hs₁
  obtain ⟨K₂, hK₂⟩ := hs₂
  refine ⟨K₁ * K₂, fun F hF ↦ ?_⟩
  have hA := (fockNorm_sumWeight hp h₁.continuous h₂.continuous hF.1.continuous).1
  have hB := (seqNorm_sumWeight hp φ₁ φ₂ Γ₁ Γ₂ F).1
  have hC := lpInt_seqNorm_sliceFst (φ₁ := φ₁) hp hΓ₁ h₂.continuous hF.1.continuous
  have hf₁' (w : ℂ) := hK₁ _ (hF.sliceFst h₁.continuous h₂ hp w)
  have hf₂ (z : ℂ) := hK₂ _ (hF.sliceSnd h₁ h₂.continuous hp z)
  have hw (w : ℂ) (K : ℝ≥0) (a b : ℝ≥0∞) (h : a ≤ K * b) :
      expWeight φ₂ w * a ≤ K * (expWeight φ₂ w * b) := by
    rw [mul_left_comm]; exact mul_le_mul_right h _
  have hz (z : ℂ) (K : ℝ≥0) (a b : ℝ≥0∞) (h : a ≤ K * b) :
      expWeight φ₁ z * a ≤ K * (expWeight φ₁ z * b) := by
    rw [mul_left_comm]; exact mul_le_mul_right h _
  rw [ENNReal.coe_mul]
  constructor
  · rw [hA, hB, mul_assoc]
    refine (lpInt_le_mul hp ENNReal.coe_ne_top fun w ↦ hw w K₁ _ _ (hf₁' w).1).trans
      (mul_le_mul_right ?_ _)
    rw [hC]
    exact lpSum_le_mul hp fun γ ↦ hz γ K₂ _ _ (hf₂ γ).1
  · rw [hA, hB, mul_comm (K₁ : ℝ≥0∞), mul_assoc]
    refine (lpSum_le_mul hp fun γ : Γ₁ ↦ hz γ K₂ _ _ (hf₂ γ).2).trans (mul_le_mul_right ?_ _)
    rw [← hC]
    exact lpInt_le_mul hp ENNReal.coe_ne_top fun w ↦ hw w K₁ _ _ (hf₁' w).2

/-- If `Γ₁ × Γ₂` is sampling, then so are `Γ₁` and `Γ₂`. -/
private lemma isSamplingSeq_factors (h₁ : IsWeight m M φ₁) (h₂ : IsWeight m M φ₂) (hp : p ≠ 0)
    (h : IsSamplingSeq (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂)) :
    IsSamplingSeq φ₁ p (lineSet Γ₁) ∧ IsSamplingSeq φ₂ p (lineSet Γ₂) := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨f₀, hf₀, hf0⟩ := exists_memFock_ne_zero h₁ hp
  obtain ⟨g₀, hg₀, hg0⟩ := exists_memFock_ne_zero h₂ hp
  have key {f g : Cn 1 → ℂ} (hf : MemFock φ₁ p f) (hg : MemFock φ₂ p g) :
      fockNorm φ₁ p f * fockNorm φ₂ p g ≤
          K * (seqNorm φ₁ p (lineSet Γ₁) f * seqNorm φ₂ p (lineSet Γ₂) g) ∧
        seqNorm φ₁ p (lineSet Γ₁) f * seqNorm φ₂ p (lineSet Γ₂) g ≤
          K * (fockNorm φ₁ p f * fockNorm φ₂ p g) := by
    obtain ⟨e1, e2⟩ := norms_tensor hp h₁.continuous h₂.continuous hf hg.1 Γ₁ Γ₂
    rw [← e1, ← e2]
    exact hK _ ⟨differentiable_tensor hf.1 hg.1, e1 ▸ ENNReal.mul_lt_top hf.2 hg.2⟩
  have h0 := key hf₀ hg₀
  have hab : seqNorm φ₁ p (lineSet Γ₁) f₀ * seqNorm φ₂ p (lineSet Γ₂) g₀ ≠ 0 := fun h ↦ by
    have := h0.1
    rw [h, mul_zero, nonpos_iff_eq_zero, mul_eq_zero] at this
    exact this.elim hf0 hg0
  have hab' : seqNorm φ₁ p (lineSet Γ₁) f₀ * seqNorm φ₂ p (lineSet Γ₂) g₀ ≠ ⊤ :=
    (h0.2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top hf₀.2 hg₀.2))).ne
  have ha := left_ne_zero_of_mul hab
  have hb := right_ne_zero_of_mul hab
  have ha' : seqNorm φ₁ p (lineSet Γ₁) f₀ ≠ ⊤ := fun h ↦ hab' (by rw [h, ENNReal.top_mul hb])
  have hb' : seqNorm φ₂ p (lineSet Γ₂) g₀ ≠ ⊤ := fun h ↦ hab' (by rw [h, ENNReal.mul_top ha])
  obtain ⟨C₁, hC₁⟩ := exists_factor_constant (ι := Cn 1 → ℂ) K hg0 hg₀.2.ne hb hb'
  obtain ⟨C₂, hC₂⟩ := exists_factor_constant (ι := Cn 1 → ℂ) K hf0 hf₀.2.ne ha ha'
  refine ⟨⟨C₁, fun f hf ↦ ?_⟩, ⟨C₂, fun g hg ↦ ?_⟩⟩
  · exact hC₁ (fockNorm φ₁ p) (seqNorm φ₁ p (lineSet Γ₁)) f (key hf hg₀).1 (key hf hg₀).2
  · have h := key hf₀ hg
    rw [mul_comm (fockNorm φ₁ p f₀), mul_comm (seqNorm φ₁ p _ f₀)] at h
    exact hC₂ (fockNorm φ₂ p) (seqNorm φ₂ p (lineSet Γ₂)) g h.1 h.2

/-- **The Claim of p. 104**, sampling, for all `0 < p ≤ ∞`: for `φ(z, w) = φ₁(z) + φ₂(w)`, the
product `Γ₁ × Γ₂`, `Γ₁` uniformly separated, is sampling if and only if `Γ₁` and `Γ₂` are. -/
theorem claim_sampling (h₁ : IsWeight m M φ₁) (h₂ : IsWeight m M φ₂) (hΓ₁ : IsSeparated δ Γ₁)
    (hp : p ≠ 0) :
    IsSamplingSeq (fun x : Cn 2 ↦ φ₁ (!₂[x 0]) + φ₂ (!₂[x 1])) p (lineSeq Γ₁ fun _ ↦ Γ₂) ↔
      IsSamplingSeq φ₁ p (lineSet Γ₁) ∧ IsSamplingSeq φ₂ p (lineSet Γ₂) := by
  exact ⟨isSamplingSeq_factors h₁ h₂ hp, fun h ↦
    isSamplingSeq_prod h₁ h₂ hΓ₁.countable hp h.1 h.2⟩

end FH
