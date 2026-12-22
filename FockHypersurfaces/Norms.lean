/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Kernel
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Comparison of norms and of weights

Auxiliary facts shared by the modules on interpolation and sampling. See `blueprint/M10b_Norms.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ} {T f : Cn n → ℂ} {φ ψ : Cn n → ℝ}

theorem IsDefining.isClosed_zeroSet (hT : IsDefining T) : IsClosed (zeroSet T) :=
  isClosed_eq hT.differentiable.continuous continuous_const

/-- A holomorphic function on `W` is continuous on `W`. -/
theorem IsHolomorphicOn.continuousOn (hf : IsHolomorphicOn T f) : ContinuousOn f (zeroSet T) := by
  intro w hw
  obtain ⟨F, hF, he⟩ := hf w hw
  refine (hF.continuousAt.continuousWithinAt (s := zeroSet T)).congr_of_eventuallyEq ?_
    (he.self_of_nhds hw).symm
  filter_upwards [mem_nhdsWithin_of_mem_nhds he, self_mem_nhdsWithin] with z h1 h2
  exact (h1 h2).symm

/-- The weighted trace of a holomorphic function on `W` is a.e. strongly measurable. -/
theorem IsHolomorphicOn.aestronglyMeasurable (hT : IsDefining T) (hf : IsHolomorphicOn T f)
    (hφ : Continuous φ) :
    AEStronglyMeasurable (fun z ↦ ‖f z‖ * Real.exp (-φ z)) (area T) :=
  (hf.continuousOn.norm.mul (Real.continuous_exp.comp hφ.neg).continuousOn).aestronglyMeasurable
    hT.isClosed_zeroSet.measurableSet

theorem isHolomorphicOn_of_differentiable {F : Cn n → ℂ} (hF : Differentiable ℂ F) :
    IsHolomorphicOn T F := by
  exact fun w _ ↦ ⟨F, hF.differentiableOn.analyticAt_of_finiteDimensional univ_mem,
    Eventually.of_forall fun _ _ ↦ rfl⟩

private lemma eLpNorm_rpow_toReal {μ : Measure (Cn n)} {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤)
    {g : Cn n → ℝ} (hg : AEStronglyMeasurable g μ) (h0 : ∀ z, 0 ≤ g z) :
    eLpNorm g p μ ^ p.toReal = ∫⁻ z, ENNReal.ofReal (g z ^ p.toReal) ∂μ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp' hg, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  congr 1 with z
  rw [Real.eNorm_eq_ofReal (h0 z), ENNReal.ofReal_rpow_of_nonneg (h0 z) hq.le]

theorem fockNorm_rpow {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) {F : Cn n → ℂ} (hF : Continuous F)
    (hφ : Continuous φ) :
    fockNorm φ p F ^ p.toReal =
      ∫⁻ z, ENNReal.ofReal ((‖F z‖ * Real.exp (-φ z)) ^ p.toReal) := by
  rw [fockNorm, ite_eq_right hp']
  exact eLpNorm_rpow_toReal hp hp'
    (hF.norm.mul (Real.continuous_exp.comp hφ.neg)).aestronglyMeasurable
    fun z ↦ by positivity

theorem traceNorm_rpow {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) (hT : IsDefining T)
    (hf : IsHolomorphicOn T f) (hφ : Continuous φ) :
    traceNorm φ p T f ^ p.toReal =
      ∫⁻ z, ENNReal.ofReal ((‖f z‖ * Real.exp (-φ z)) ^ p.toReal) ∂area T := by
  rw [traceNorm, ite_eq_right hp']
  exact eLpNorm_rpow_toReal hp hp' (hf.aestronglyMeasurable hT hφ) fun z ↦ by positivity

private lemma weighted_le_of_abs_sub_le {C a : ℝ} (ha : 0 ≤ a) {x y : ℝ} (h : |x - y| ≤ C) :
    a * Real.exp (-x) ≤ Real.exp C * (a * Real.exp (-y)) := by
  rw [mul_left_comm, ← Real.exp_add]
  gcongr
  linarith [(abs_le.1 h).1]

private lemma eLpNorm_le_const_mul {μ : Measure (Cn n)} {p : ℝ≥0∞} (hp' : p ≠ ⊤)
    {g h : Cn n → ℝ} (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ)
    (hg0 : ∀ z, 0 ≤ g z) (hh0 : ∀ z, 0 ≤ h z) {c : ℝ} (hc : 0 ≤ c) (hle : ∀ z, g z ≤ c * h z) :
    eLpNorm g p μ ≤ ENNReal.ofReal c * eLpNorm h p μ := by
  by_cases hp : p = 0
  · simp [hp, hg]
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  rw [← ENNReal.rpow_le_rpow_iff hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    eLpNorm_rpow_toReal hp hp' hg hg0, eLpNorm_rpow_toReal hp hp' hh hh0,
    ENNReal.ofReal_rpow_of_nonneg hc hq.le, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc _), ← Real.mul_rpow hc (hh0 z)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hg0 z) (hle z) hq.le)

/-- Weights at bounded distance have equivalent norms. -/
theorem fockNorm_le_of_abs_sub_le {C : ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ z, |φ z - ψ z| ≤ C) {F : Cn n → ℂ} (hF : Continuous F) (p : ℝ≥0∞) :
    fockNorm φ p F ≤ ENNReal.ofReal (Real.exp C) * fockNorm ψ p F := by
  unfold fockNorm
  split_ifs
  · refine iSup_le fun z ↦ ?_
    refine (ENNReal.ofReal_le_ofReal
      (weighted_le_of_abs_sub_le (norm_nonneg (F z)) (h z))).trans ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos C).le]
    gcongr
    exact le_iSup (fun w ↦ ENNReal.ofReal (‖F w‖ * Real.exp (-ψ w))) z
  · exact eLpNorm_le_const_mul ‹_›
      (hF.norm.mul (Real.continuous_exp.comp hφ.neg)).aestronglyMeasurable
      (hF.norm.mul (Real.continuous_exp.comp hψ.neg)).aestronglyMeasurable
      (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (Real.exp_pos C).le
      fun z ↦ weighted_le_of_abs_sub_le (norm_nonneg (F z)) (h z)

theorem traceNorm_le_of_abs_sub_le {C : ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ z, |φ z - ψ z| ≤ C) (hT : IsDefining T) (hf : IsHolomorphicOn T f) (p : ℝ≥0∞) :
    traceNorm φ p T f ≤ ENNReal.ofReal (Real.exp C) * traceNorm ψ p T f := by
  unfold traceNorm
  split_ifs
  · refine iSup₂_le fun z hz ↦ ?_
    refine (ENNReal.ofReal_le_ofReal
      (weighted_le_of_abs_sub_le (norm_nonneg (f z)) (h z))).trans ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos C).le]
    gcongr
    exact le_iSup₂ (f := fun w (_ : w ∈ zeroSet T) ↦
      ENNReal.ofReal (‖f w‖ * Real.exp (-ψ w))) z hz
  · exact eLpNorm_le_const_mul ‹_› (hf.aestronglyMeasurable hT hφ)
      (hf.aestronglyMeasurable hT hψ) (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      (Real.exp_pos C).le fun z ↦ weighted_le_of_abs_sub_le (norm_nonneg (f z)) (h z)

private lemma continuous_levi_of_contDiff (hφ : ContDiff ℝ 2 φ) (v : Cn n) :
    Continuous (fun x ↦ levi φ x v) := by
  have h (w : Cn n) : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ φ) x w w) :=
    (((hφ.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).clm_apply continuous_const
  exact ((h v).add (h (I • v))).div_const 4

private lemma integrable_mul_test {g χ : Cn n → ℝ} (hg : Continuous g) (hχ : IsTest univ χ) :
    Integrable (fun z ↦ g z * χ z) :=
  (hg.mul hχ.contDiff.continuous).integrable_of_hasCompactSupport hχ.hasCompactSupport.mul_left

/-- A continuous function whose integrals against all nonnegative test functions are nonnegative
is nonnegative. -/
private lemma nonneg_of_integral_mul_test {g : Cn n → ℝ} (hg : Continuous g)
    (h : ∀ χ : Cn n → ℝ, IsTest univ χ → (∀ z, 0 ≤ χ z) → 0 ≤ ∫ z, g z * χ z) (z₀ : Cn n) :
    0 ≤ g z₀ := by
  by_contra! hlt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hg.continuousAt.eventually_lt_const hlt)
  obtain ⟨k, hk⟩ := exists_isCutoff n (half_pos hr) (half_lt_self hr)
  set χ : Cn n → ℝ := fun x ↦ k (x - z₀)
  have ht : IsTest univ χ :=
    ⟨hk.isTest.contDiff.comp (contDiff_id.sub contDiff_const),
      hk.isTest.hasCompactSupport.comp_homeomorph (Homeomorph.subRight z₀), subset_univ _⟩
  have h0 (x : Cn n) : 0 ≤ χ x := (hk.mem_Icc _).1
  have hle (x : Cn n) : 0 ≤ -(g x * χ x) := by
    by_cases hx : χ x = 0
    · simp [hx]
    have hx' : x - z₀ ∈ ball (0 : Cn n) r :=
      hk.isTest.tsupport_subset (subset_tsupport k hx)
    have hgx : g x < 0 := hball x (by rwa [mem_ball, dist_eq_norm, ← mem_ball_zero_iff])
    exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg hgx.le (h0 x))
  have h1 : χ z₀ = 1 := hk.eq_one _ (by simp [(half_pos hr).le])
  have hpos : 0 < ∫ x, -(g x * χ x) :=
    (hg.mul ht.contDiff.continuous).neg.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      ht.hasCompactSupport.mul_left.neg hle (x := z₀) (by simp [h1, hlt.ne])
  rw [integral_neg] at hpos
  linarith [h χ ht h0]

/-- For a weight of class `C²` the bounds on the Levi form hold pointwise. -/
theorem isWeight_iff_of_contDiff {m M : ℝ} (hφ : ContDiff ℝ 2 φ) :
    IsWeight m M φ ↔ 0 < m ∧ ∀ z v, levi φ z v ∈ Icc (m * ‖v‖ ^ 2) (M * ‖v‖ ^ 2) := by
  have hibp (χ : Cn n → ℝ) (hχ : IsTest univ χ) (v : Cn n) :
      ∫ z, φ z * levi χ z v = ∫ z, levi φ z v * χ z :=
    integral_mul_levi isOpen_univ hφ.contDiffOn hχ v
  have hc (v : Cn n) := continuous_levi_of_contDiff hφ v
  have hsub (a : ℝ) (v : Cn n) (χ : Cn n → ℝ) (hχ : IsTest univ χ) :
      ∫ z, (levi φ z v - a) * χ z = (∫ z, levi φ z v * χ z) - a * ∫ z, χ z := by
    simp_rw [sub_mul]
    rw [integral_sub (integrable_mul_test (hc v) hχ) (integrable_mul_test continuous_const hχ),
      integral_const_mul]
  have hsub' (a : ℝ) (v : Cn n) (χ : Cn n → ℝ) (hχ : IsTest univ χ) :
      ∫ z, (a - levi φ z v) * χ z = a * (∫ z, χ z) - ∫ z, levi φ z v * χ z := by
    simp_rw [sub_mul]
    rw [integral_sub (integrable_mul_test continuous_const hχ) (integrable_mul_test (hc v) hχ),
      integral_const_mul]
  constructor
  · intro h
    refine ⟨h.pos, fun z v ↦ ⟨?_, ?_⟩⟩
    · refine sub_nonneg.1 (nonneg_of_integral_mul_test (g := fun x ↦ levi φ x v - m * ‖v‖ ^ 2)
        ((hc v).sub continuous_const)
        (fun χ hχ h0 ↦ ?_) z)
      rw [hsub _ v χ hχ, ← hibp χ hχ]
      exact sub_nonneg.2 (h.le_integral χ hχ h0 v)
    · refine sub_nonneg.1 (nonneg_of_integral_mul_test (g := fun x ↦ M * ‖v‖ ^ 2 - levi φ x v)
        (continuous_const.sub (hc v))
        (fun χ hχ h0 ↦ ?_) z)
      rw [hsub' _ v χ hχ, ← hibp χ hχ]
      exact sub_nonneg.2 (h.integral_le χ hχ h0 v)
  · rintro ⟨hm, h⟩
    refine ⟨hφ.continuous, hm, fun χ hχ h0 v ↦ ?_, fun χ hχ h0 v ↦ ?_⟩
    · rw [hibp χ hχ, ← integral_const_mul]
      exact integral_mono (integrable_mul_test continuous_const hχ)
        (integrable_mul_test (hc v) hχ) fun z ↦ mul_le_mul_of_nonneg_right (h z v).1 (h0 z)
    · rw [hibp χ hχ, ← integral_const_mul]
      exact integral_mono (integrable_mul_test (hc v) hχ)
        (integrable_mul_test continuous_const hχ)
        fun z ↦ mul_le_mul_of_nonneg_right (h z v).2 (h0 z)

theorem IsWeight.add_mul_norm_sub_sq {m M N : ℝ} (hφ : IsWeight m M φ) (hN : 0 < m + N)
    (z₀ : Cn n) : IsWeight (m + N) (M + N) (fun z ↦ φ z + N * ‖z - z₀‖ ^ 2) := by
  set q : Cn n → ℝ := fun z ↦ ‖z - z₀‖ ^ 2 with hq
  have hq2 : ContDiff ℝ 2 q := (contDiff_id.sub contDiff_const).norm_sq ℂ
  have key (χ : Cn n → ℝ) (hχ : IsTest univ χ) (v : Cn n) :
      ∫ z, (φ z + N * q z) * levi χ z v =
        (∫ z, φ z * levi χ z v) + N * (‖v‖ ^ 2 * ∫ z, χ z) := by
    have hlc : Continuous (fun z ↦ levi χ z v) :=
      continuous_levi_of_contDiff (contDiff_infty.1 hχ.contDiff 2) v
    have hls : HasCompactSupport (fun z ↦ levi χ z v) := by
      refine HasCompactSupport.intro (hχ.hasCompactSupport.fderiv ℝ |>.fderiv ℝ) fun x hx ↦ ?_
      simp [levi, image_eq_zero_of_notMem_tsupport hx]
    have hint {g : Cn n → ℝ} (hg : Continuous g) : Integrable (fun z ↦ g z * levi χ z v) :=
      (hg.mul hlc).integrable_of_hasCompactSupport hls.mul_left
    have h1 : ∫ z, q z * levi χ z v = ‖v‖ ^ 2 * ∫ z, χ z := by
      rw [integral_mul_levi isOpen_univ hq2.contDiffOn hχ v, ← integral_const_mul]
      simp_rw [hq, levi_norm_sub_sq]
    rw [← h1, ← integral_const_mul, ← integral_add (hint hφ.continuous)
      ((hint hq2.continuous).const_mul N)]
    congr 1 with z
    ring
  refine ⟨hφ.continuous.add (continuous_const.mul hq2.continuous), hN,
    fun χ hχ h0 v ↦ ?_, fun χ hχ h0 v ↦ ?_⟩
  · rw [key χ hχ]
    linarith [hφ.le_integral χ hχ h0 v]
  · rw [key χ hχ]
    linarith [hφ.integral_le χ hχ h0 v]

end FH
