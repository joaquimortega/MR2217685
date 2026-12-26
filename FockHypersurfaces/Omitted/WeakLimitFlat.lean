/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Omitted.WeakLimit
import FockHypersurfaces.Omitted.FlatCondition
import FockHypersurfaces.Omitted.LogConvergence
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Lemma 6.3: weak limits of the translates of a uniformly flat hypersurface

See `blueprint/M21_Omitted.md`, part A.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace FH

variable {n : ℕ}

/-- The average of `log |T|` has a bounded Levi form. -/
private lemma abs_levi_avg_log_le {T : Cn n → ℂ} {r₁ r₂ C : ℝ} {k : Cn n → ℝ}
    (hk : IsCutoff r₁ r₂ k) (hK : 0 < ∫ ζ, k ζ) (hC : 0 ≤ C) (hT : IsDefining T)
    (hmass : ∀ z v, leviMass (fun x ↦ Real.log ‖T x‖) z r₂ v ≤ ENNReal.ofReal (C * ‖v‖ ^ 2))
    (z v : Cn n) :
    |levi (fun z ↦ (∫ ζ, k ζ)⁻¹ * avg k (fun x ↦ Real.log ‖T x‖) z) z v|
      ≤ C / (∫ ζ, k ζ) * ‖v‖ ^ 2 := by
  set K := ∫ ζ, k ζ
  have h0 := hT.exists_ne_zero
  have hui := locallyIntegrable_log_norm hT.differentiable h0
  have hsm := contDiff_avg hk.isTest.to_univ hui
  have hlow : 0 ≤ levi (avg k fun x ↦ Real.log ‖T x‖) z v := by
    rw [levi_avg hk.isTest.to_univ hui]
    exact integral_log_norm_mul_levi_nonneg hT.differentiable h0
      (hk.isTest.to_univ.comp_sub_univ z) (fun x ↦ (hk.mem_Icc _).1) v
  have hup := (ofReal_levi_avg_log_le hT.differentiable h0 hk z v).trans (hmass z v)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hup
  rw [levi_const_mul _ (contDiff_infty.1 hsm 2).contDiffAt,
    abs_of_nonneg (mul_nonneg (inv_nonneg.2 hK.le) hlow), inv_mul_eq_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hup hK.le

/-- The factor `e^{-H}` that normalizes a defining function of a uniformly flat hypersurface:
`|T e^{-H}|` is bounded on balls, and bounded below away from `W`, uniformly in `T`. -/
private lemma exists_normalization (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ → ℝ) (H : (Cn n → ℂ) → Cn n → ℂ),
      (∀ T, IsDefining T → IsUniformlyFlat ε T → Differentiable ℂ (H T) ∧
        ∀ R, ∀ z ∈ ball (0 : Cn n) R, ‖T z * cexp (-H T z)‖ ≤ Real.exp (C R)) ∧
      ∀ R η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ T, IsDefining T → IsUniformlyFlat ε T →
        ∀ z ∈ ball (0 : Cn n) R, (∀ w ∈ zeroSet T, η ≤ dist z w) →
          c ≤ ‖T z * cexp (-H T z)‖ := by
  obtain ⟨k, hk⟩ := exists_isCutoff n (r₁ := 1 / 2) (r₂ := 1) (by norm_num) (by norm_num)
  set K := ∫ ζ, k ζ
  have hK : 0 < K := hk.integral_pos (by norm_num)
  obtain ⟨Cm, hCm, hmass⟩ := leviMass_log_le_of_flat n hε 1
  obtain ⟨C, hC⟩ := exists_gauge_ball n (Cm / K)
  set L : (Cn n → ℂ) → Cn n → ℝ := fun T z ↦ K⁻¹ * avg k (fun x ↦ Real.log ‖T x‖) z with hL
  have key (T : Cn n → ℂ) : ∃ H : Cn n → ℂ, IsDefining T → IsUniformlyFlat ε T →
      Differentiable ℂ H ∧ ∀ R, ∀ z ∈ ball (0 : Cn n) R, |L T z - (H z).re| ≤ C R := by
    by_cases h : IsDefining T ∧ IsUniformlyFlat ε T
    swap
    · exact ⟨0, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ h⟩
    obtain ⟨hT, hW⟩ := h
    have h0 := hT.exists_ne_zero
    have hui := locallyIntegrable_log_norm hT.differentiable h0
    have hsm := contDiff_avg hk.isTest.to_univ hui
    have hlevi := abs_levi_avg_log_le hk hK hCm hT (hmass T hT hW)
    obtain ⟨H, hH, hbd⟩ := hC (L T) (contDiff_const.mul hsm) hlevi 0
    exact ⟨H, fun _ _ ↦ ⟨hH, hbd⟩⟩
  choose H hH using key
  have hnorm (T : Cn n → ℂ) (z : Cn n) (hz : T z ≠ 0) :
      ‖T z * cexp (-H T z)‖ = Real.exp (Real.log ‖T z‖ - (H T z).re) := by
    rw [norm_mul, Complex.norm_exp, neg_re, sub_eq_add_neg, Real.exp_add,
      Real.exp_log (norm_pos_iff.2 hz)]
  refine ⟨C, H, fun T hT hW ↦ ⟨(hH T hT hW).1, fun R z hz ↦ ?_⟩, fun R η hη ↦ ?_⟩
  · rcases eq_or_ne (T z) 0 with h0 | h0
    · rw [h0, zero_mul, norm_zero]; positivity
    obtain ⟨C', hC'⟩ := singularity_bounds n hε (r₁ := 1 / 2) (by norm_num) one_pos hk
    have h1 := (hC' T hT hW z h0).1
    have h2 : Real.log ‖T z‖ ≤ L T z := by
      rw [hL, le_inv_mul_iff₀ hK, mul_comm]
      exact h1
    rw [hnorm T z h0, Real.exp_le_exp]
    linarith [(abs_le.1 ((hH T hT hW).2 R z hz)).2]
  · obtain ⟨C', hC'⟩ := singularity_bounds n hε (r₁ := 1 / 2) (by norm_num) hη hk
    refine ⟨Real.exp (-C R - C' / K), Real.exp_pos _, fun T hT hW z hz hfar ↦ ?_⟩
    have h0 : T z ≠ 0 := fun h0 ↦ by
      have := hfar z h0
      rw [dist_self] at this
      linarith
    have h1 := (hC' T hT hW z h0).2 hfar
    have h2 : L T z ≤ Real.log ‖T z‖ + C' / K := by
      rw [hL, inv_mul_le_iff₀ hK, mul_add, mul_div_cancel₀ _ hK.ne', mul_comm K]
      exact h1
    rw [hnorm T z h0, Real.exp_le_exp]
    linarith [(abs_le.1 ((hH T hT hW).2 R z hz)).1]

/-- Points of the limit hypersurface are limits of points of the hypersurfaces, if `|f_k|` is
bounded below away from them. -/
private lemma exists_tendsto_mem_zeroSet {f : ℕ → Cn n → ℂ} {F : Cn n → ℂ}
    (hf : ∀ k, IsDefining (f k)) (h : TendstoLocallyUniformly f F atTop)
    (hlow : ∀ R η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ k, ∀ z ∈ ball (0 : Cn n) R,
      (∀ w ∈ zeroSet (f k), η ≤ dist z w) → c ≤ ‖f k z‖)
    {w : Cn n} (hw : w ∈ zeroSet F) :
    ∃ b : ℕ → Cn n, (∀ᶠ k in atTop, b k ∈ zeroSet (f k)) ∧ Tendsto b atTop (𝓝 w) := by
  have hnear (η : ℝ) (hη : 0 < η) : ∀ᶠ k in atTop, ∃ w' ∈ zeroSet (f k), dist w w' < η := by
    obtain ⟨c, hc, hb⟩ := hlow (‖w‖ + 1) η hη
    have ht := ((tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ w)).norm
    rw [show F w = 0 from hw, norm_zero] at ht
    filter_upwards [ht.eventually_lt_const hc] with k hk
    by_contra! hcon
    exact (hb k w (mem_ball_zero_iff.2 (lt_add_one _)) hcon).not_gt hk
  have key (k : ℕ) : ∃ b : Cn n, (zeroSet (f k)).Nonempty →
      b ∈ zeroSet (f k) ∧ ∀ w' ∈ zeroSet (f k), dist w b ≤ dist w w' := by
    by_cases hne : (zeroSet (f k)).Nonempty
    · obtain ⟨b, hb, -, hmin⟩ := exists_forall_dist_le (hf k) hne w
      exact ⟨b, fun _ ↦ ⟨hb, hmin⟩⟩
    · exact ⟨0, fun h ↦ absurd h hne⟩
  choose b hb using key
  refine ⟨b, ?_, Metric.tendsto_nhds.2 fun η hη ↦ ?_⟩
  · filter_upwards [hnear 1 one_pos] with k hk
    obtain ⟨w', hw', -⟩ := hk
    exact (hb k ⟨w', hw'⟩).1
  · filter_upwards [hnear η hη] with k hk
    obtain ⟨w', hw', hlt⟩ := hk
    rw [dist_comm]
    exact ((hb k ⟨w', hw'⟩).2 w' hw').trans_lt hlt

/-- Factors `e^{-H}` without zeros do not change the weak limit of `log |T|`. -/
private lemma leviTendsto_log_norm_of_mul_exp {T H : ℕ → Cn n → ℂ} {F : Cn n → ℂ}
    (hT : ∀ k, IsDefining (T k)) (hH : ∀ k, Differentiable ℂ (H k)) (hF : IsDefining F)
    (h : TendstoLocallyUniformly (fun k z ↦ T k z * cexp (-H k z)) F atTop) :
    LeviTendsto (fun k z ↦ Real.log ‖T k z‖) (fun z ↦ Real.log ‖F z‖) := by
  intro χ hχ v
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hg := continuous_levi hχ2 v
  have hgc := hasCompactSupport_levi_apply hχ.hasCompactSupport v
  have hS (k : ℕ) := (hT k).mul_exp (hH k)
  refine (tendsto_integral_log_norm_mul (fun k ↦ (hS k).differentiable) hF.differentiable
    hF.exists_ne_zero h hg hgc).congr fun k ↦ ?_
  have han (z : Cn n) : AnalyticAt ℂ (H k) z :=
    (hH k).differentiableOn.analyticAt_of_finiteDimensional univ_mem
  have hre : ContDiff ℝ 2 fun z ↦ (H k z).re :=
    reCLM.contDiff.comp ((hH k).contDiff_of_finiteDimensional.restrict_scalars ℝ)
  have h0 : ∫ x, (H k x).re * levi χ x v = 0 := by
    rw [integral_mul_levi isOpen_univ hre.contDiffOn hχ]
    simp [levi_re_eq_zero (han _)]
  have hi1 : Integrable fun x ↦ Real.log ‖T k x * cexp (-H k x)‖ * levi χ x v :=
    (locallyIntegrable_log_norm (hS k).differentiable
      (hS k).exists_ne_zero).integrable_smul_right_of_hasCompactSupport hg hgc
  have hi2 : Integrable fun x ↦ (H k x).re * levi χ x v :=
    hre.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hg hgc
  have heq : ∫ x, Real.log ‖T k x‖ * levi χ x v
      = ∫ x, (Real.log ‖T k x * cexp (-H k x)‖ * levi χ x v + (H k x).re * levi χ x v) := by
    refine integral_congr_ae ?_
    filter_upwards [(hT k).ae_ne_zero] with x hx
    rw [← add_mul, norm_mul, Complex.norm_exp,
      Real.log_mul (norm_ne_zero_iff.2 hx) (Real.exp_ne_zero _), Real.log_exp, neg_re,
      neg_add_cancel_right]
  rw [heq, integral_add hi1 hi2, h0, add_zero]

/-- The strong form of Lemma 6.3: up to factors `e^{-H_k}` without zeros, the defining functions of
the translates converge locally uniformly, and each point of `V` is a limit of points of the
translates of `W`. -/
theorem exists_weakLimit_defining {ε : ℝ} {T : Cn n → ℂ} (hT : IsDefining T)
    (hW : IsUniformlyFlat ε T) (a : ℕ → Cn n) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ S : Cn n → ℂ, IsDefining S ∧ IsUniformlyFlat ε S ∧
      LeviTendsto (fun k z ↦ Real.log ‖T (z + a (κ k))‖) (fun z ↦ Real.log ‖S z‖) ∧
      (∃ H : ℕ → Cn n → ℂ, (∀ k, Differentiable ℂ (H k)) ∧
        TendstoLocallyUniformly (fun k z ↦ T (z + a (κ k)) * cexp (-H k z)) S atTop) ∧
      ∀ w ∈ zeroSet S, ∃ b : ℕ → Cn n, (∀ᶠ k in atTop, T (b k + a (κ k)) = 0) ∧
        Tendsto b atTop (𝓝 w) := by
  have hε := hW.pos
  obtain ⟨C, H, hup, hlow⟩ := exists_normalization n hε
  set Tk : ℕ → Cn n → ℂ := fun k z ↦ T (z + a k)
  have hTk (k : ℕ) : IsDefining (Tk k) := hT.comp_add (a k)
  have hWk (k : ℕ) : IsUniformlyFlat ε (Tk k) := hW.comp_add (a k)
  set f : ℕ → Cn n → ℂ := fun k z ↦ Tk k z * cexp (-H (Tk k) z)
  have hH (k : ℕ) := (hup _ (hTk k) (hWk k)).1
  have hf (k : ℕ) : IsDefining (f k) := (hTk k).mul_exp (hH k)
  have hfW (k : ℕ) : IsUniformlyFlat ε (f k) := (hWk k).mul_exp (hTk k).differentiable (hH k)
  have hbdd : TauCeti.IsLocallyBoundedOn f univ := by
    refine TauCeti.isLocallyBoundedOn_def.2 fun K _ hK ↦ ?_
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    exact ⟨Real.exp (C R), fun k z hz ↦ (hup _ (hTk k) (hWk k)).2 R z (hR hz)⟩
  obtain ⟨κ, S, hκ, hS, hconv⟩ :=
    TauCeti.montel isOpen_univ (fun k ↦ (hf k).differentiable.differentiableOn) hbdd
  rw [differentiableOn_univ] at hS
  rw [tendstoLocallyUniformlyOn_univ] at hconv
  have hlowf (R η : ℝ) (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧ ∀ k, ∀ z ∈ ball (0 : Cn n) R,
      (∀ w ∈ zeroSet (f (κ k)), η ≤ dist z w) → c ≤ ‖f (κ k) z‖ := by
    obtain ⟨c, hc, h⟩ := hlow R η hη
    refine ⟨c, hc, fun k z hz hfar ↦ h _ (hTk _) (hWk _) z hz ?_⟩
    rwa [zeroSet_mul_exp] at hfar
  have happ (w : Cn n) (hw : w ∈ zeroSet S) : ∃ b : ℕ → Cn n,
      (∀ᶠ k in atTop, b k ∈ zeroSet (f (κ k))) ∧ Tendsto b atTop (𝓝 w) ∧
        Tendsto (fun k ↦ fderiv ℂ (f (κ k)) (b k)) atTop (𝓝 (fderiv ℂ S w)) := by
    obtain ⟨b, hbm, hb⟩ := exists_tendsto_mem_zeroSet (fun k ↦ hf (κ k)) hconv hlowf hw
    exact ⟨b, hbm, hb, tendsto_fderiv_of_tendstoLocallyUniformly
      (fun k ↦ (hf (κ k)).differentiable) hS hconv hb⟩
  have hSd : IsDefining S := by
    refine ⟨hS, fun w hw h0 ↦ ?_⟩
    obtain ⟨b, hbm, hb, hd⟩ := happ w hw
    obtain ⟨c, hc, h⟩ := hlow (‖w‖ + 1 + ε) (ε / 2) (by positivity)
    have hge : c / (ε / 2) ≤ ‖fderiv ℂ S w‖ := by
      refine ge_of_tendsto hd.norm ?_
      filter_upwards [hbm, hb.eventually (ball_mem_nhds w one_pos)] with k hk hk1
      refine le_norm_fderiv_of_normal (hf (κ k)) (hfW (κ k)) hk hc fun z hz hfar ↦ ?_
      rw [zeroSet_mul_exp] at hfar
      refine h _ (hTk _) (hWk _) z ?_ hfar
      have h1 : ‖b k - w‖ < 1 := (dist_eq_norm (b k) w).symm.trans_lt hk1
      rw [dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      linarith [norm_le_norm_add_norm_sub' z (b k), norm_le_norm_add_norm_sub' (b k) w]
    rw [h0, norm_zero] at hge
    exact hge.not_gt (by positivity)
  refine ⟨κ, hκ, S, hSd, isUniformlyFlat_of_tendsto hε (fun k ↦ hf (κ k)) (fun k ↦ hfW (κ k))
    happ, leviTendsto_log_norm_of_mul_exp (fun k ↦ hTk (κ k)) (fun k ↦ hH (κ k)) hSd hconv,
    ⟨fun k ↦ H (Tk (κ k)), fun k ↦ hH (κ k), hconv⟩, fun w hw ↦ ?_⟩
  obtain ⟨b, hbm, hb, -⟩ := happ w hw
  refine ⟨b, hbm.mono fun k hk ↦ ?_, hb⟩
  rw [zeroSet_mul_exp] at hk
  exact hk

/-- **Lemma 6.3**: every sequence of translates of a uniformly flat hypersurface has a subsequence
that converges weakly to a uniformly flat hypersurface (possibly empty), with the same
thickness. -/
theorem lemma63 {ε : ℝ} {T : Cn n → ℂ} (hT : IsDefining T) (hW : IsUniformlyFlat ε T)
    (a : ℕ → Cn n) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ S : Cn n → ℂ, IsDefining S ∧ IsUniformlyFlat ε S ∧
      LeviTendsto (fun k z ↦ Real.log ‖T (z + a (κ k))‖) (fun z ↦ Real.log ‖S z‖) := by
  obtain ⟨κ, hκ, S, hS, hflat, hconv, -⟩ := exists_weakLimit_defining hT hW a
  exact ⟨κ, hκ, S, hS, hflat, hconv⟩

end FH
