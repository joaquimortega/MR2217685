/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Omitted.WeakLimit
public import FockHypersurfaces.Sampling
public import FockHypersurfaces.Patching.Cover

/-!
# Lemmas 6.8, 6.9 and 6.10: sampling sequences in a sampling hypersurface

See `blueprint/M21_Omitted.md`, part C.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace FH

variable {n : ℕ} {m M : ℝ} {φ : Cn n → ℝ}

lemma IsSeparatedSet.countable {δ : ℝ} {A : Set (Cn n)} (hA : IsSeparatedSet δ A) :
    A.Countable := by
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun a ↦ ball a (δ / 2))
    (fun a ha b hb hab ↦ ball_disjoint_ball ?_) (fun _ _ ↦ isOpen_ball)
    (fun a _ ↦ nonempty_ball.2 (half_pos hA.1))
  rw [add_halves]
  exact hA.2 a ha b hb hab

private lemma ofReal_rpow_weight_le {φ ψ : Cn n → ℝ} {C b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q)
    {x : Cn n} (h : |φ x - ψ x| ≤ C) :
    ENNReal.ofReal ((b * Real.exp (-φ x)) ^ q) ≤
      ENNReal.ofReal (Real.exp (C * q)) * ENNReal.ofReal ((b * Real.exp (-ψ x)) ^ q) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_mul,
    ← Real.mul_rpow (Real.exp_pos _).le (by positivity)]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hq)
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hb
  linarith [(abs_le.1 h).1]

/-- A smooth weight uniformly close to a weight. -/
private lemma IsWeight.exists_smooth_weight (hφ : IsWeight m M φ) :
    ∃ ψ : Cn n → ℝ, ContDiff ℝ 2 ψ ∧ IsWeight m M ψ ∧ (∀ z v, levi ψ z v ≤ M * ‖v‖ ^ 2) ∧
      ∀ x, |φ x - ψ x| ≤ max M 0 := by
  obtain ⟨ψ, hψ, hlevi, hnear⟩ := hφ.exists_smooth_uniformly_near
  have hψ2 : ContDiff ℝ 2 ψ := contDiff_infty.1 hψ 2
  exact ⟨ψ, hψ2, (isWeight_iff_of_contDiff hψ2).2 ⟨hφ.pos, hlevi⟩, fun z v ↦ (hlevi z v).2,
    fun x ↦ abs_sub_comm (ψ x) (φ x) ▸ hnear x⟩

lemma fockNorm_top_lt_top_of_memFock (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : p ≠ 0)
    {F : Cn n → ℂ} (hF : MemFock φ p F) : fockNorm φ ⊤ F < ⊤ := by
  rcases eq_or_ne p ⊤ with rfl | hp'
  · exact hF.2
  obtain ⟨ψ, hψ2, hψ, hlevi, hnear⟩ := hφ.exists_smooth_weight
  have hnear' (x : Cn n) : |ψ x - φ x| ≤ max M 0 := abs_sub_comm (φ x) (ψ x) ▸ hnear x
  have hFψ : MemFock ψ p F := ⟨hF.1, lt_of_le_of_lt
    (fockNorm_le_of_abs_sub_le hψ.continuous hφ.continuous hnear' hF.1.continuous p)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.2)⟩
  exact lt_of_le_of_lt
    (fockNorm_le_of_abs_sub_le hφ.continuous hψ.continuous hnear hF.1.continuous ⊤)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (fockNorm_top_lt_top hψ hψ2 hlevi hp hp' hFψ))

private lemma seqNorm_top_le_fockNorm_top (φ : Cn n → ℝ) (A : Set (Cn n)) (F : Cn n → ℂ) :
    seqNorm φ ⊤ A F ≤ fockNorm φ ⊤ F := by
  rw [seqNorm, ite_eq_left rfl]
  exact iSup₂_le fun s _ ↦ ofReal_le_fockNorm_top φ F s

private lemma seqNorm_rpow {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) (φ : Cn n → ℝ)
    (A : Set (Cn n)) (F : Cn n → ℂ) :
    seqNorm φ p A F ^ p.toReal =
      ∑' s : A, ENNReal.ofReal ((‖F s‖ * Real.exp (-φ s)) ^ p.toReal) := by
  rw [seqNorm, ite_eq_right hp', one_div, ENNReal.rpow_inv_rpow (ENNReal.toReal_pos hp hp').ne']
  exact tsum_congr fun s ↦
    ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg

/-- **Lemma 6.8**: a sampling hypersurface for `BF^∞_φ` contains a uniformly separated sampling
sequence. -/
theorem lemma68 (hφ : IsWeight m M φ) {T : Cn n → ℂ} (h : IsSampling φ ∞ T) :
    ∃ δ : ℝ, ∃ A ⊆ zeroSet T, IsSeparatedSet δ A ∧ IsSamplingSeq φ ∞ A := by
  obtain ⟨K, hK⟩ := h
  set η : ℝ := 1 / (2 * (K + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hmod⟩ := exists_modulus n m M hη0
  obtain ⟨A, hAW, hsep, hnet⟩ := exists_separated_net (zeroSet T) hδ
  refine ⟨δ, A, hAW, ⟨hδ, fun a ha b hb hab ↦ hsep ha hb hab⟩, max (2 * K) 1, fun F hF ↦ ⟨?_, ?_⟩⟩
  swap
  · refine (seqNorm_top_le_fockNorm_top φ A F).trans (le_mul_of_one_le_left' ?_)
    exact_mod_cast le_max_right (2 * K) 1
  rcases eq_or_ne (seqNorm φ ⊤ A F) ⊤ with hS | hS
  · rw [hS, ENNReal.mul_top]
    · exact le_top
    · exact_mod_cast (zero_lt_one.trans_le (le_max_right (2 * K) 1)).ne'
  set N := (fockNorm φ ⊤ F).toReal
  set S := (seqNorm φ ⊤ A F).toReal with hSdef
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have _ : 0 ≤ S := ENNReal.toReal_nonneg
  have htr : traceNorm φ ⊤ T F ≤ ENNReal.ofReal (S + η * N) := by
    rw [traceNorm_top]
    refine iSup₂_le fun w hw ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨a, ha, hwa⟩ := hnet w hw
    have h1 : ‖F a‖ * Real.exp (-φ a) ≤ S := by
      refine (ENNReal.ofReal_le_iff_le_toReal hS).1 ?_
      rw [seqNorm, ite_eq_left rfl]
      exact le_iSup₂ (f := fun s _ ↦ ENNReal.ofReal (‖F s‖ * Real.exp (-φ s))) a ha
    have h2 := (le_abs_self _).trans (hmod φ hφ F hF w a hwa)
    linarith
  have h3 : N ≤ K * (S + η * N) := by
    have h := ENNReal.toReal_mono (by finiteness) ((hK F hF).1.trans (mul_le_mul_right htr _))
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)] at h
  have h4 : K * η ≤ 1 / 2 := by
    rw [hη, mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have h5 : N ≤ 2 * K * S := by nlinarith [mul_le_mul_of_nonneg_right h4 hN0]
  have h6 : fockNorm φ ⊤ F ≤ ENNReal.ofReal (2 * K * S) := by
    rw [← ENNReal.ofReal_toReal hF.2.ne]
    exact ENNReal.ofReal_le_ofReal h5
  refine h6.trans ?_
  rw [ENNReal.ofReal_mul (by positivity), hSdef, ENNReal.ofReal_toReal hS]
  refine mul_le_mul_left ?_ _
  rw [show (2 * K : ℝ) = ((2 * K : ℝ≥0) : ℝ) by simp, ENNReal.ofReal_coe_nnreal]
  exact_mod_cast le_max_left (2 * K) 1

/-- The bound at `z` of `F` by its values on `A` with a Gaussian factor: apply the sampling
inequality for `φ + e|w|²` to `F(w) e^{2e⟨z, w⟩ - e|z|²}`. -/
private lemma ofReal_le_iSup_gaussian {A : Set (Cn n)} {e : ℝ} (he : 0 < e) {K : ℝ≥0}
    (hK : ∀ G : Cn n → ℂ, MemFock (fun z ↦ φ z + e * ‖z‖ ^ 2) ⊤ G →
      fockNorm (fun z ↦ φ z + e * ‖z‖ ^ 2) ⊤ G ≤
        K * seqNorm (fun z ↦ φ z + e * ‖z‖ ^ 2) ⊤ A G)
    {F : Cn n → ℂ} (hF : Differentiable ℂ F) (hFb : fockNorm φ ⊤ F < ⊤) (z : Cn n) :
    ENNReal.ofReal (‖F z‖ * Real.exp (-φ z)) ≤ K * ⨆ s ∈ A,
      ENNReal.ofReal (‖F s‖ * Real.exp (-φ s) * Real.exp (-e * ‖z - s‖ ^ 2)) := by
  set ψ : Cn n → ℝ := fun z ↦ φ z + e * ‖z‖ ^ 2 with hψ
  set G : Cn n → ℂ := fun w ↦ F w * cexp (2 * e * inner ℂ z w - e * ‖z‖ ^ 2) with hG
  have hGa (w : Cn n) : ‖G w‖ * Real.exp (-ψ w) =
      ‖F w‖ * Real.exp (-φ w) * Real.exp (-e * ‖z - w‖ ^ 2) := by
    have h1 : (2 * e * inner ℂ z w - e * ‖z‖ ^ 2 : ℂ).re =
        2 * e * RCLike.re (inner ℂ z w) - e * ‖z‖ ^ 2 := by
      simp [← ofReal_pow]
    simp only [hG, hψ, norm_mul, Complex.norm_exp, h1]
    simp only [mul_assoc, ← Real.exp_add]
    rw [norm_sub_sq (𝕜 := ℂ)]
    congr 2
    ring
  have hGd : Differentiable ℂ G := by
    have : Differentiable ℂ fun w : Cn n ↦ inner ℂ z w := (innerSL ℂ z).differentiable
    exact hF.mul (((this.const_mul _).sub_const _).cexp)
  have hGm : MemFock ψ ⊤ G := by
    refine ⟨hGd, lt_of_le_of_lt ?_ hFb⟩
    rw [fockNorm_top, fockNorm_top]
    refine iSup_mono fun w ↦ ENNReal.ofReal_le_ofReal ?_
    rw [hGa]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    nlinarith [sq_nonneg ‖z - w‖]
  have hz : ‖G z‖ * Real.exp (-ψ z) = ‖F z‖ * Real.exp (-φ z) := by rw [hGa]; simp
  rw [← hz]
  refine (ofReal_le_fockNorm_top ψ G z).trans ((hK G hGm).trans_eq ?_)
  rw [seqNorm, ite_eq_left rfl]
  simp_rw [hGa]

/-- The lower sampling inequality of Lemma 6.9 for `p < ∞`. -/
private lemma exists_fockNorm_le_seqNorm {A : Set (Cn n)} (hA : A.Countable) {e : ℝ} (he : 0 < e)
    {K : ℝ≥0} {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) (hφ : Continuous φ) :
    ∃ D : ℝ≥0, ∀ F : Cn n → ℂ, Continuous F → (∀ z, ENNReal.ofReal (‖F z‖ * Real.exp (-φ z)) ≤
        K * ⨆ s ∈ A,
          ENNReal.ofReal (‖F s‖ * Real.exp (-φ s) * Real.exp (-e * ‖z - s‖ ^ 2))) →
      fockNorm φ p F ≤ D * seqNorm φ p A F := by
  set q := p.toReal
  have hq0 : 0 < q := ENNReal.toReal_pos hp hp'
  set I := ∫⁻ ζ : Cn n, ENNReal.ofReal (Real.exp (-(q * e) * ‖ζ‖ ^ 2)) with hI
  have hItop : I ≠ ⊤ :=
    (integrable_exp_neg_mul_norm_sq (by positivity)).lintegral_lt_top.ne
  set E : ℝ≥0∞ := (K : ℝ≥0∞) ^ q * I with hE
  have hEtop : E ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.coe_ne_top) hItop
  refine ⟨(E ^ q⁻¹).toNNReal, fun F hF h ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hq0.le) hEtop)]
  have : Countable A := hA.to_subtype
  set b : A → ℝ≥0∞ := fun s ↦ ENNReal.ofReal ((‖F s‖ * Real.exp (-φ s)) ^ q) with hb
  have hpt (z : Cn n) : ENNReal.ofReal ((‖F z‖ * Real.exp (-φ z)) ^ q) ≤
      (K : ℝ≥0∞) ^ q * ∑' s : A, b s * ENNReal.ofReal (Real.exp (-(q * e) * ‖z - s‖ ^ 2)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le]
    refine (ENNReal.rpow_le_rpow (h z) hq0.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    refine mul_le_mul_right ((ENNReal.le_rpow_inv_iff hq0).1 (iSup₂_le fun s hs ↦
      (ENNReal.le_rpow_inv_iff hq0).2 ?_)) _
    refine le_trans (le_of_eq ?_) (le_tsum _ (⟨s, hs⟩ : A))
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      ENNReal.ofReal_mul (by positivity), ← Real.exp_mul]
    congr 3
    ring
  refine (ENNReal.rpow_le_rpow_iff hq0).1 ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.rpow_inv_rpow hq0.ne',
    fockNorm_rpow hp hp' hF hφ, seqNorm_rpow hp hp']
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.coe_ne_top),
    lintegral_tsum fun s ↦ (by fun_prop : Measurable fun z : Cn n ↦
      b s * ENNReal.ofReal (Real.exp (-(q * e) * ‖z - s‖ ^ 2))).aemeasurable,
    hE, mul_assoc, ← ENNReal.tsum_mul_left (a := I)]
  congr 1
  refine tsum_congr fun s ↦ ?_
  rw [lintegral_const_mul' _ _ (by simp [hb]), mul_comm, hI,
    lintegral_sub_right_eq_self (fun ζ : Cn n ↦
      ENNReal.ofReal (Real.exp (-(q * e) * ‖ζ‖ ^ 2))) (s : Cn n)]

/-- The sub-mean value property of `|F|^q e^{-qφ}` on a ball of any radius. -/
lemma exists_ofReal_le_lintegral_ball (hφ : IsWeight m M φ) {q R : ℝ} (hq : 0 < q)
    (hR : 0 < R) :
    ∃ C : ℝ≥0, ∀ F : Cn n → ℂ, Differentiable ℂ F → ∀ z,
      ENNReal.ofReal ((‖F z‖ * Real.exp (-φ z)) ^ q) ≤
        C * ∫⁻ x in ball z R, ENNReal.ofReal ((‖F x‖ * Real.exp (-φ x)) ^ q) := by
  obtain ⟨ψ, hψ2, hψ, hlevi, hnear⟩ := hφ.exists_smooth_weight
  have hnear' (x : Cn n) : |ψ x - φ x| ≤ max M 0 := abs_sub_comm (φ x) (ψ x) ▸ hnear x
  obtain ⟨k, hk⟩ := exists_isCutoff n (half_pos hR) (half_lt_self hR)
  have hk0 : 0 < ∫ ζ, k ζ := hk.integral_pos (half_pos hR)
  set M₀ := max M 0
  set c : ℝ := Real.exp (q * M₀ * R ^ 2) / ∫ ζ, k ζ
  have hc : 0 ≤ c := by positivity
  set e : ℝ≥0∞ := ENNReal.ofReal (Real.exp (M₀ * q))
  refine ⟨(e * ENNReal.ofReal c * e).toNNReal, fun F hF z ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (by finiteness)]
  set a : Cn n → ℝ := fun x ↦ ‖F x‖ * Real.exp (-ψ x)
  have haq : Continuous fun x ↦ a x ^ q :=
    (hF.continuous.norm.mul (Real.continuous_exp.comp hψ.continuous.neg)).rpow_const
      fun _ ↦ Or.inr hq.le
  have ha0 (x) : 0 ≤ a x ^ q := by positivity
  have hsub := weighted_submean (R := R) (M := M₀) (p := q) (z := z) (F := F)
    (le_max_right _ _) hq hk.isCircledKernel hF.differentiableOn hψ2.contDiffOn
    fun x _ v ↦ (hlevi x v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hint : IntegrableOn (fun x ↦ a x ^ q) (ball z R) :=
    (haq.continuousOn.integrableOn_compact (isCompact_closedBall z R)).mono_set
      ball_subset_closedBall
  have h1 : ∫ ζ, k ζ * a (z + ζ) ^ q ≤ ∫ x in ball z R, a x ^ q := by
    rw [← integral_indicator measurableSet_ball,
      ← integral_add_left_eq_self ((ball z R).indicator fun x ↦ a x ^ q) z]
    refine integral_mono_of_nonneg (ae_of_all _ fun ζ ↦ mul_nonneg (hk.mem_Icc ζ).1 (ha0 _))
      (((integrable_indicator_iff measurableSet_ball).2 hint).comp_add_left z)
      (ae_of_all _ fun ζ ↦ ?_)
    change k ζ * a (z + ζ) ^ q ≤ (ball z R).indicator (fun x ↦ a x ^ q) (z + ζ)
    by_cases hζ : k ζ = 0
    · simp only [hζ, zero_mul]
      exact indicator_nonneg (fun _ _ ↦ ha0 _) _
    have hmem : z + ζ ∈ ball z R := by
      simpa [mem_ball_iff_norm] using hk.norm_lt_of_ne_zero hζ
    rw [indicator_of_mem hmem]
    exact mul_le_of_le_one_left (ha0 _) (hk.mem_Icc ζ).2
  have h2 : a z ^ q ≤ c * ∫ x in ball z R, a x ^ q := by
    rw [show c * ∫ x in ball z R, a x ^ q =
      Real.exp (q * M₀ * R ^ 2) * (∫ x in ball z R, a x ^ q) / ∫ ζ, k ζ by ring, le_div_iff₀ hk0]
    exact hsub.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
  have h3 : ENNReal.ofReal (a z ^ q) ≤
      ENNReal.ofReal c * ∫⁻ x in ball z R, ENNReal.ofReal (a x ^ q) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ ha0), ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal h2
  refine (ofReal_rpow_weight_le (ψ := ψ) (norm_nonneg _) hq.le (hnear z)).trans ?_
  rw [mul_assoc e, mul_assoc e, mul_assoc (ENNReal.ofReal c)]
  refine mul_le_mul_right (h3.trans (mul_le_mul_right ?_ _)) _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun x ↦ ofReal_rpow_weight_le (norm_nonneg _) hq.le (hnear' x)

/-- Point evaluations are uniformly bounded on `BF^p_φ`. -/
theorem exists_weighted_le_fockNorm (hφ : IsWeight m M φ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ C : ℝ≥0, ∀ f : Cn n → ℂ, Differentiable ℂ f → ∀ z,
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ C * fockNorm φ p f := by
  rcases eq_or_ne p ⊤ with rfl | hp'
  · refine ⟨1, fun f _ z ↦ ?_⟩
    rw [ENNReal.coe_one, one_mul]
    exact ofReal_le_fockNorm_top φ f z
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  obtain ⟨C, hC⟩ := exists_ofReal_le_lintegral_ball hφ hq0 one_pos
  refine ⟨((C : ℝ≥0∞) ^ p.toReal⁻¹).toNNReal, fun f hf z ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (by finiteness)]
  refine (ENNReal.rpow_le_rpow_iff hq0).1 ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.rpow_inv_rpow hq0.ne',
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
    fockNorm_rpow hp hp' hf.continuous hφ.continuous]
  exact (hC f hf _).trans (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)

/-- The upper sampling inequality for separated sequences. -/
private lemma exists_seqNorm_le_fockNorm (hφ : IsWeight m M φ) {δ : ℝ} {A : Set (Cn n)}
    (hA : IsSeparatedSet δ A) {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ D : ℝ≥0, ∀ F : Cn n → ℂ, Differentiable ℂ F → seqNorm φ p A F ≤ D * fockNorm φ p F := by
  rcases eq_or_ne p ⊤ with rfl | hp'
  · exact ⟨1, fun F _ ↦ by simpa using seqNorm_top_le_fockNorm_top φ A F⟩
  set q := p.toReal
  have hq0 : 0 < q := ENNReal.toReal_pos hp hp'
  obtain ⟨C, hC⟩ := exists_ofReal_le_lintegral_ball hφ hq0 (half_pos hA.1)
  refine ⟨((C : ℝ≥0∞) ^ q⁻¹).toNNReal, fun F hF ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (by finiteness)]
  refine (ENNReal.rpow_le_rpow_iff hq0).1 ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.rpow_inv_rpow hq0.ne',
    seqNorm_rpow hp hp', fockNorm_rpow hp hp' hF.continuous hφ.continuous]
  have : Countable A := hA.countable.to_subtype
  refine (tsum_le_tsum fun s : A ↦ hC F hF s).trans ?_
  have hdisj : Pairwise (Function.onFun Disjoint fun s : A ↦ ball (s : Cn n) (δ / 2)) :=
    fun a b hab ↦ ball_disjoint_ball <| by
      rw [add_halves]
      exact hA.2 a a.property b b.property (Subtype.coe_injective.ne hab)
  rw [ENNReal.tsum_mul_left, ← lintegral_iUnion (fun _ ↦ measurableSet_ball) hdisj]
  exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- **Lemma 6.9**, for all `0 < p ≤ ∞`: a uniformly separated sampling sequence for
`BF^∞_{φ + e|z|²}` is a sampling sequence for `BF^p_φ`. -/
theorem lemma69 (hφ : IsWeight m M φ) {e δ : ℝ} (he : 0 < e) {A : Set (Cn n)}
    (hA : IsSeparatedSet δ A) (h : IsSamplingSeq (fun z ↦ φ z + e * ‖z‖ ^ 2) ∞ A) {p : ℝ≥0∞}
    (hp : p ≠ 0) : IsSamplingSeq φ p A := by
  obtain ⟨K, hK⟩ := h
  have hpt {F : Cn n → ℂ} (hF : MemFock φ p F) :=
    ofReal_le_iSup_gaussian (φ := φ) (A := A) he (K := K) (fun G hG ↦ (hK G hG).1) hF.1
      (fockNorm_top_lt_top_of_memFock hφ hp hF)
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, ∀ F : Cn n → ℂ, MemFock φ p F →
      fockNorm φ p F ≤ D * seqNorm φ p A F := by
    rcases eq_or_ne p ⊤ with rfl | hp'
    · refine ⟨K, fun F hF ↦ ?_⟩
      rw [fockNorm_top]
      refine iSup_le fun z ↦ (hpt hF z).trans (mul_le_mul_right ?_ _)
      rw [seqNorm, ite_eq_left rfl]
      refine iSup₂_mono fun s _ ↦ ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_))
      nlinarith [sq_nonneg ‖z - s‖]
    · obtain ⟨D, hD⟩ := exists_fockNorm_le_seqNorm (K := K) hA.countable he hp hp' hφ.continuous
      exact ⟨D, fun F hF ↦ hD F hF.1.continuous (hpt hF)⟩
  obtain ⟨D', hD'⟩ := exists_seqNorm_le_fockNorm hφ hA hp
  refine ⟨max D D', fun F hF ↦ ⟨(hD F hF).trans ?_, (hD' F hF.1).trans ?_⟩⟩
  · exact mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_left _ _)) _
  · exact mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_right _ _)) _

/-- Balls of radius `R` around the points of a set with boundedly many points near each point have
bounded overlap. -/
theorem tsum_indicator_ball_le {A : Set (Cn n)} {N : ℕ} {R : ℝ}
    (hN : ∀ z (t : Finset (Cn n)), ↑t ⊆ A → (∀ a ∈ t, dist a z ≤ R) → t.card ≤ N)
    (g : Cn n → ℝ≥0∞) (x : Cn n) :
    ∑' s : A, (ball (s : Cn n) R).indicator g x ≤ N * g x := by
  classical
  refine CompleteLattice.summable.tsum_le_of_sum_le fun u ↦ ?_
  simp only [indicator_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_left (Nat.cast_le.2 ?_) _
  set v := u.filter fun s : A ↦ x ∈ ball (s : Cn n) R
  rw [← Finset.card_map (Function.Embedding.subtype (· ∈ A))]
  refine hN x _ (fun a ha ↦ ?_) fun a ha ↦ ?_
  · obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
    exact b.property
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    rw [dist_comm]
    exact (mem_ball.1 (Finset.mem_filter.1 hb).2).le

/-- The values on a separated sequence in a uniformly flat hypersurface are controlled by the norm
on the hypersurface. -/
private lemma exists_seqNorm_le_traceNorm (hφ : IsWeight m M φ) {ε δ : ℝ} {T : Cn n → ℂ}
    (hT : IsDefining T) (hW : IsUniformlyFlat ε T) {A : Set (Cn n)} (hAW : A ⊆ zeroSet T)
    (hA : IsSeparatedSet δ A) {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ D : ℝ≥0, ∀ F : Cn n → ℂ, Differentiable ℂ F → seqNorm φ p A F ≤ D * traceNorm φ p T F := by
  rcases eq_or_ne p ⊤ with rfl | hp'
  · refine ⟨1, fun F _ ↦ ?_⟩
    rw [ENNReal.coe_one, one_mul, seqNorm, ite_eq_left rfl, traceNorm_top]
    exact iSup₂_le fun s hs ↦
      le_iSup₂ (f := fun w _ ↦ ENNReal.ofReal (‖F w‖ * Real.exp (-φ w))) s (hAW hs)
  set q := p.toReal
  have hq0 : 0 < q := ENNReal.toReal_pos hp hp'
  obtain ⟨ψ, hψ2, hψ, hlevi, hnear⟩ := hφ.exists_smooth_weight
  have hnear' (x : Cn n) : |ψ x - φ x| ≤ max M 0 := abs_sub_comm (φ x) (ψ x) ▸ hnear x
  obtain ⟨C, hC⟩ := trace_submean n (M := M) (p := q) hW.pos hq0
  obtain ⟨N, hN⟩ := exists_card_le n hA.1 1
  set e : ℝ≥0∞ := ENNReal.ofReal (Real.exp (max M 0 * q))
  set e' : ℝ≥0∞ := ENNReal.ofReal (Real.exp (max M 0))
  set E : ℝ≥0∞ := e * C * N * e' ^ q with hE
  have hEtop : E ≠ ⊤ := by
    have : e' ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top
    finiteness
  refine ⟨(E ^ q⁻¹).toNNReal, fun F hF ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hq0.le) hEtop)]
  have hFh : IsHolomorphicOn T F := isHolomorphicOn_of_differentiable hF
  set g : Cn n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((‖F x‖ * Real.exp (-ψ x)) ^ q) with hg
  have hgm : Measurable g := (((hF.continuous.norm.mul
    (Real.continuous_exp.comp hψ.continuous.neg)).rpow_const
      fun _ ↦ Or.inr hq0.le).measurable).ennreal_ofReal
  have : Countable A := hA.countable.to_subtype
  have h1 : ∑' s : A, ∫⁻ x in ball (s : Cn n) 1, g x ∂area T ≤ N * ∫⁻ x, g x ∂area T := by
    simp_rw [← lintegral_indicator measurableSet_ball]
    rw [← lintegral_tsum fun s : A ↦ (hgm.indicator measurableSet_ball).aemeasurable,
      ← lintegral_const_mul _ hgm]
    exact lintegral_mono fun x ↦ tsum_indicator_ball_le (hN A fun a ha b hb ↦ hA.2 a ha b hb) g x
  refine (ENNReal.rpow_le_rpow_iff hq0).1 ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.rpow_inv_rpow hq0.ne', seqNorm_rpow hp hp']
  have h2 (s : A) : ENNReal.ofReal ((‖F s‖ * Real.exp (-φ s)) ^ q) ≤
      e * C * ∫⁻ x in ball (s : Cn n) 1, g x ∂area T := by
    refine (ofReal_rpow_weight_le (ψ := ψ) (norm_nonneg _) hq0.le (hnear _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right (hC T hT hW ψ hψ2 hlevi F hFh s (hAW s.property)) _
  refine (tsum_le_tsum h2).trans ?_
  rw [ENNReal.tsum_mul_left, hE, mul_assoc (e * C * N)]
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [hg, ← traceNorm_rpow hp hp' hT hFh hψ.continuous, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
  exact ENNReal.rpow_le_rpow
    (traceNorm_le_of_abs_sub_le hψ.continuous hφ.continuous hnear' hT hFh p) hq0.le

/-- The trace of an entire function on a uniformly flat hypersurface is controlled by its norm. -/
private lemma exists_traceNorm_le_fockNorm (hφ : IsWeight m M φ) {ε : ℝ} {T : Cn n → ℂ}
    (hT : IsDefining T) (hW : IsUniformlyFlat ε T) {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ D : ℝ≥0, ∀ F : Cn n → ℂ, Differentiable ℂ F → traceNorm φ p T F ≤ D * fockNorm φ p F := by
  rcases eq_or_ne p ⊤ with rfl | hp'
  · exact ⟨1, fun F _ ↦ by simpa using traceNorm_top_le_fockNorm_top φ T F⟩
  set q := p.toReal
  have hq0 : 0 < q := ENNReal.toReal_pos hp hp'
  obtain ⟨ψ, hψ2, hψ, hlevi, hnear⟩ := hφ.exists_smooth_weight
  have hnear' (x : Cn n) : |ψ x - φ x| ≤ max M 0 := abs_sub_comm (φ x) (ψ x) ▸ hnear x
  obtain ⟨C, hC⟩ := lintegral_area_le n (M := M) (p := q) hW.pos hq0
  set e : ℝ≥0∞ := ENNReal.ofReal (Real.exp (max M 0))
  have hCtop : (C : ℝ≥0∞) ^ q⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hq0.le) ENNReal.coe_ne_top
  refine ⟨(e * (C : ℝ≥0∞) ^ q⁻¹ * e).toNNReal, fun F hF ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (by finiteness), mul_assoc, mul_assoc]
  have hFh : IsHolomorphicOn T F := isHolomorphicOn_of_differentiable hF
  refine (traceNorm_le_of_abs_sub_le hφ.continuous hψ.continuous hnear hT hFh p).trans
    (mul_le_mul_right ?_ _)
  have h1 : traceNorm ψ p T F ≤ (C : ℝ≥0∞) ^ q⁻¹ * fockNorm ψ p F := by
    refine (ENNReal.rpow_le_rpow_iff hq0).1 ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.rpow_inv_rpow hq0.ne',
      traceNorm_rpow hp hp' hT hFh hψ.continuous, fockNorm_rpow hp hp' hF.continuous hψ.continuous]
    exact hC T hT hW ψ hψ2 hlevi F hF
  exact h1.trans (mul_le_mul_right
    (fockNorm_le_of_abs_sub_le hψ.continuous hφ.continuous hnear' hF.continuous p) _)

/-- **Lemma 6.10**: a uniformly flat hypersurface that contains a uniformly separated sampling
sequence for `BF^p_φ` is sampling for `BF^p_φ`. -/
theorem lemma610 (hφ : IsWeight m M φ) {ε δ : ℝ} {T : Cn n → ℂ} (hT : IsDefining T)
    (hW : IsUniformlyFlat ε T) {A : Set (Cn n)} (hAW : A ⊆ zeroSet T) (hA : IsSeparatedSet δ A)
    {p : ℝ≥0∞} (hp : p ≠ 0) (h : IsSamplingSeq φ p A) : IsSampling φ p T := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨D, hD⟩ := exists_seqNorm_le_traceNorm hφ hT hW hAW hA hp
  obtain ⟨D', hD'⟩ := exists_traceNorm_le_fockNorm hφ hT hW hp
  refine ⟨max (K * D) D', fun F hF ↦ ⟨?_, (hD' F hF.1).trans ?_⟩⟩
  · refine (hK F hF).1.trans ((mul_le_mul_right (hD F hF.1) _).trans ?_)
    rw [← mul_assoc, ← ENNReal.coe_mul]
    exact mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_left _ _)) _
  · exact mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_right _ _)) _

end FH
