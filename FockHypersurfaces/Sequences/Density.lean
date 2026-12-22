/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Sequences.Schur
public import FockHypersurfaces.Sequences.Slices

/-!
# The density of `Γ × ℂ`, and the domination hypothesis for averages in the first variable

See `blueprint/M20_Sequences.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

/-- The number of points of `Γ` near `w`, as a sum of indicator functions. -/
private theorem tsum_indicator_ball_eq_count {δ : ℝ} {Γ : Set ℂ} (hΓ : IsSeparated δ Γ) (w : ℂ)
    (r : ℝ) :
    ∑' γ : Γ, (ball (γ : ℂ) r).indicator (1 : ℂ → ℝ≥0∞) w =
      ENNReal.ofReal (count Γ w r) := by
  classical
  have hfin : (Γ ∩ ball w r).Finite :=
    (hΓ.finite_inter (isCompact_closedBall w r)).subset
      (inter_subset_inter_right _ ball_subset_closedBall)
  have hmem (γ : ℂ) : w ∈ ball γ r ↔ γ ∈ ball w r := mem_ball_comm
  rw [tsum_subtype Γ fun γ ↦ (ball γ r).indicator (1 : ℂ → ℝ≥0∞) w,
    tsum_eq_sum (s := hfin.toFinset)]
  · rw [count, ncard_eq_toFinset_card _ hfin, ENNReal.ofReal_natCast, Finset.card_eq_sum_ones,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [Finite.mem_toFinset] at hγ
    rw [indicator_of_mem hγ.1, indicator_of_mem ((hmem γ).2 hγ.2), Pi.one_apply, Nat.cast_one]
  · intro γ hγ
    refine indicator_apply_eq_zero.2 fun hγΓ ↦ indicator_of_notMem (fun h ↦ hγ ?_) _
    rw [Finite.mem_toFinset]
    exact ⟨hγΓ, (hmem γ).1 h⟩

/-- The lengths in the lines `{γ} × ℂ` of the sections of a ball are controlled by the number of
points of `Γ` near the first variable, averaged over a slightly larger ball. -/
private theorem tsum_sections_le {δ r ρ : ℝ} (hr : 0 < r) {Γ : Set ℂ} (hΓ : IsSeparated δ Γ)
    (z : Cn 2) :
    ENNReal.ofReal (Real.pi * r ^ 2) *
        ∑' γ : Γ, ∫⁻ ζ, (ball z ρ).indicator 1 (cnPair ((γ : ℂ), ζ)) ≤
      ∫⁻ x in ball z (ρ + r), ENNReal.ofReal (count Γ (x 0) r) := by
  have : Countable Γ := hΓ.countable.to_subtype
  have hc : Continuous fun x : Cn 2 ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous
  set F : Γ → Cn 2 → ℝ≥0∞ := fun γ x ↦
    (ball z (ρ + r)).indicator 1 x * (ball (γ : ℂ) r).indicator 1 (x 0)
  have hF (γ : Γ) : Measurable (F γ) :=
    (measurable_one.indicator measurableSet_ball).mul
      ((measurable_one.indicator measurableSet_ball).comp hc.measurable)
  have h1 : ∫⁻ x in ball z (ρ + r), ENNReal.ofReal (count Γ (x 0) r) =
      ∑' γ : Γ, ∫⁻ x, F γ x := by
    rw [← lintegral_tsum fun γ ↦ (hF γ).aemeasurable, ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.tsum_mul_left, tsum_indicator_ball_eq_count hΓ]
    by_cases hx : x ∈ ball z (ρ + r)
    · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  rw [h1, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun γ ↦ ?_
  rw [← measurePreserving_cnPair.lintegral_comp (hF γ), Measure.volume_eq_prod,
    lintegral_prod_symm (fun p ↦ F γ (cnPair p))
      ((hF γ).comp measurePreserving_cnPair.measurable).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ζ ↦ ?_
  by_cases hζ : cnPair ((γ : ℂ), ζ) ∈ ball z ρ
  swap
  · simp [indicator_of_notMem hζ]
  rw [indicator_of_mem hζ, Pi.one_apply, mul_one]
  have hvol : volume (ball (γ : ℂ) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
    rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr.le,
      mul_comm]
    congr 1
    exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm
  rw [← hvol, ← lintegral_indicator_one measurableSet_ball]
  refine lintegral_mono fun w ↦ ?_
  by_cases hw : w ∈ ball (γ : ℂ) r
  swap
  · simp [indicator_of_notMem hw]
  have h2 : cnPair (w, ζ) ∈ ball z (ρ + r) := by
    have h3 : dist (cnPair (w, ζ)) (cnPair ((γ : ℂ), ζ)) = dist w γ := by
      simp [cnPair, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq dist_nonneg]
    rw [mem_ball] at hζ hw ⊢
    have := dist_triangle (cnPair (w, ζ)) (cnPair ((γ : ℂ), ζ)) z
    linarith
  have h4 : cnPair (w, ζ) 0 = w := by simp [cnPair]
  simp only [F]
  rw [h4, indicator_of_mem h2, Pi.one_apply, one_mul]

/-- Enlarging the ball by `r` changes the mass of the weight by a small factor only. -/
private theorem leviMass_enlarge {m M c r ρ : ℝ} {φ : Cn 2 → ℝ} (hm : 0 < m) (hc : 0 < c)
    (hc' : c ≤ 1 / 2) (hr : 0 < r) (hρ0 : 0 < ρ) (hφ : IsWeight m M φ) (hφ2 : ContDiff ℝ 2 φ)
    (hsmall : (1 - c) * max M 0 * ((ρ + r) ^ 4 - ρ ^ 4) ≤ c / 2 * m * ρ ^ 4) (z v : Cn 2) :
    ENNReal.ofReal (1 - c) * leviMass φ z (ρ + r) v ≤
      ENNReal.ofReal (1 - c / 2) * leviMass φ z ρ v := by
  have hb := ((isWeight_iff_of_contDiff hφ2).1 hφ).2
  have hlev0 (x u : Cn 2) : 0 ≤ levi φ x u :=
    le_trans (mul_nonneg hm.le (sq_nonneg _)) (hb x u).1
  have h1c : 0 ≤ 1 - c := by linarith
  set L := leviMass φ z ρ v with hL
  set V := volume (ball (0 : Cn 2) 1)
  have hvol (t : ℝ) (ht : 0 < t) : volume (ball z t) = ENNReal.ofReal (t ^ 4) * V := by
    have h4 : Module.finrank ℝ (Cn 2) = 4 := by
      rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    rw [Measure.addHaar_ball_of_pos volume z ht, h4]
  set q := ‖v‖ ^ 2
  have hq0 : 0 ≤ q := sq_nonneg _
  -- the mass in the larger ball
  have hbig : leviMass φ z (ρ + r) v ≤
      L + ENNReal.ofReal (max M 0 * q) * (ENNReal.ofReal ((ρ + r) ^ 4 - ρ ^ 4) * V) := by
    have hsub : ball z ρ ⊆ ball z (ρ + r) := ball_subset_ball (by linarith)
    rw [hL, leviMass_eq_lintegral hφ2 hlev0, leviMass_eq_lintegral hφ2 hlev0,
      ← lintegral_inter_add_sdiff _ (ball z (ρ + r)) (measurableSet_ball (x := z) (ε := ρ)),
      inter_eq_right.2 hsub]
    refine add_le_add le_rfl ?_
    have hd : volume (ball z (ρ + r) \ ball z ρ) = ENNReal.ofReal ((ρ + r) ^ 4 - ρ ^ 4) * V := by
      rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
        hvol _ (by linarith), hvol _ hρ0, ENNReal.ofReal_sub _ (by positivity),
        ENNReal.sub_mul fun _ _ ↦ measure_ball_lt_top.ne]
    rw [← hd, ← setLIntegral_const]
    refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
    exact (hb x v).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq0)
  have hLlow : ENNReal.ofReal (m * q) * (ENNReal.ofReal (ρ ^ 4) * V) ≤ L := by
    rw [← hvol ρ hρ0]
    exact (hφ.leviMass_mem z v ρ).1
  have hfinal : ENNReal.ofReal (1 - c) * leviMass φ z (ρ + r) v ≤
      ENNReal.ofReal (1 - c / 2) * L := by
    have h2 : ENNReal.ofReal (1 - c / 2) = ENNReal.ofReal (1 - c) + ENNReal.ofReal (c / 2) := by
      rw [← ENNReal.ofReal_add h1c (by positivity)]
      ring_nf
    rw [h2, add_mul]
    refine (mul_le_mul_right hbig _).trans ?_
    rw [mul_add]
    refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_right hLlow _))
    have hM0 : 0 ≤ max M 0 := le_max_right _ _
    simp only [← mul_assoc]
    refine mul_le_mul_left ?_ V
    rw [← ENNReal.ofReal_mul h1c, ← ENNReal.ofReal_mul (mul_nonneg h1c (mul_nonneg hM0 hq0)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ c / 2),
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (mul_nonneg hm.le hq0))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_right hsmall hq0
    linear_combination this
  exact hfinal

/-- The integrals of a test function `0 ≤ χ ≤ 1` over the lines are bounded by the lengths of
the sections of the ball. -/
private theorem ofReal_tsum_integral_le {z : Cn 2} {ρ : ℝ} {χ : Cn 2 → ℝ}
    (hχ : IsTest (ball z ρ) χ) (hχ0 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (Γ : Set ℂ) :
    ENNReal.ofReal (∑' γ : Γ, ∫ ζ, χ !₂[(γ : ℂ), ζ]) ≤
      ∑' γ : Γ, ∫⁻ ζ, (ball z ρ).indicator 1 (cnPair ((γ : ℂ), ζ)) := by
  have hnn (γ : Γ) : 0 ≤ ∫ ζ, χ !₂[(γ : ℂ), ζ] := integral_nonneg fun ζ ↦ (hχ0 _).1
  by_cases hs : Summable fun γ : Γ ↦ ∫ ζ, χ !₂[(γ : ℂ), ζ]
  swap
  · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
    exact bot_le
  rw [ENNReal.ofReal_tsum_of_nonneg hnn hs]
  refine tsum_le_tsum fun γ ↦ ?_
  by_cases hi : Integrable fun ζ ↦ χ !₂[(γ : ℂ), ζ]
  swap
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ζ ↦ (hχ0 _).1)]
  refine lintegral_mono fun ζ ↦ ?_
  change ENNReal.ofReal (χ (cnPair ((γ : ℂ), ζ))) ≤ _
  by_cases hx : cnPair ((γ : ℂ), ζ) ∈ ball z ρ
  · rw [indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hχ0 _).2
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχ.tsupport_subset h),
      ENNReal.ofReal_zero]
    exact bot_le
/-- Condition (9) gives the hypothesis of Theorem 1 for `Γ × ℂ` at a large scale. -/
theorem exists_density_lines {m M c r : ℝ} (hm : 0 < m) (hc : 0 < c) (hc' : c ≤ 1 / 2)
    (hr : 0 < r) :
    ∃ ρ > 0, ∀ (φ : Cn 2 → ℝ) (σ : ℂ → ℂ) (Γ : Set ℂ) (δ : ℝ), IsWeight m M φ →
      ContDiff ℝ 2 φ → IsSeparated δ Γ → Differentiable ℂ σ → (∀ z, σ z = 0 ↔ z ∈ Γ) →
      (∀ z ∈ Γ, deriv σ z ≠ 0) →
      (∀ x : Cn 2, count Γ (x 0) r / (2 * r ^ 2) * (leviMatrix φ x 1 1).re ≤
        (1 - c) * (leviMatrix φ x).det.re) →
      ∀ z v : Cn 2, leviMass (fun x ↦ Real.log ‖σ (x 0)‖) z ρ v ≤
        ENNReal.ofReal (1 - c / 2) * leviMass φ z ρ v := by
  have hev : ∀ᶠ ρ : ℝ in atTop,
      (1 - c) * max M 0 * ((1 + r / ρ) ^ 4 - 1) < c / 2 * m := by
    have h : Tendsto (fun ρ : ℝ ↦ (1 - c) * max M 0 * ((1 + r / ρ) ^ 4 - 1)) atTop
        (𝓝 ((1 - c) * max M 0 * ((1 + 0) ^ 4 - 1))) :=
      (((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).pow 4).sub_const
        1).const_mul _
    rw [add_zero, one_pow, sub_self, mul_zero] at h
    exact h.eventually_lt_const (by positivity)
  obtain ⟨ρ, hρ, hρ0⟩ := (hev.and (eventually_gt_atTop 0)).exists
  have hsmall : (1 - c) * max M 0 * ((ρ + r) ^ 4 - ρ ^ 4) ≤ c / 2 * m * ρ ^ 4 := by
    have h1 : (ρ + r) ^ 4 - ρ ^ 4 = ((1 + r / ρ) ^ 4 - 1) * ρ ^ 4 := by
      field_simp
    rw [h1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hρ.le (by positivity)
  refine ⟨ρ, hρ0, fun φ σ Γ δ hφ hφ2 hΓ hσ h0 h1 h9 z v ↦ ?_⟩
  have hb := ((isWeight_iff_of_contDiff hφ2).1 hφ).2
  have hlev0 (x u : Cn 2) : 0 ≤ levi φ x u :=
    le_trans (mul_nonneg hm.le (sq_nonneg _)) (hb x u).1
  have h1c : 0 ≤ 1 - c := by linarith
  have hpt (x : Cn 2) : ‖v 0‖ ^ 2 / (2 * r ^ 2) * count Γ (x 0) r ≤ (1 - c) * levi φ x v := by
    obtain ⟨hH, hS, hSv, -⟩ := levi_schur hφ hφ2 x
    set q := (leviMatrix φ x 1 1).re
    set S := (leviMatrix φ x).det.re / q with hSd
    have hq : 0 < q := hm.trans_le hH.1
    have h2 : count Γ (x 0) r / (2 * r ^ 2) ≤ (1 - c) * S := by
      rw [hSd, ← mul_div_assoc, le_div_iff₀ hq]
      exact h9 x
    calc ‖v 0‖ ^ 2 / (2 * r ^ 2) * count Γ (x 0) r
        = count Γ (x 0) r / (2 * r ^ 2) * ‖v 0‖ ^ 2 := by ring
      _ ≤ (1 - c) * S * ‖v 0‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ ≤ (1 - c) * levi φ x v := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hSv v) h1c
  have hfinal := leviMass_enlarge hm hc hc' hr hρ0 hφ hφ2 hsmall z v
  refine iSup_le fun χ ↦ iSup_le fun hχ ↦ iSup_le fun hχ0 ↦ le_trans ?_ hfinal
  have hχu : IsTest univ χ := ⟨hχ.contDiff, hχ.hasCompactSupport, subset_univ _⟩
  rw [integral_log_norm_mul_levi_two hΓ hσ h0 h1 hχu v,
    ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi / 2 * ‖v 0‖ ^ 2)]
  have hsec := ofReal_tsum_integral_le hχ hχ0 Γ
  have hsplit : ENNReal.ofReal (Real.pi / 2 * ‖v 0‖ ^ 2) =
      ENNReal.ofReal (‖v 0‖ ^ 2 / (2 * r ^ 2)) * ENNReal.ofReal (Real.pi * r ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [leviMass_eq_lintegral hφ2 hlev0, hsplit, mul_assoc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right ((mul_le_mul_right hsec _).trans (tsum_sections_le hr hΓ z)) _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul h1c]
  exact ENNReal.ofReal_le_ofReal (hpt x)

/-- The average over `ℂ¹ × {0}` against a cut-off: the basic properties of the measure. -/
private theorem exists_line_measure {r r₂ : ℝ} {k : Cn 1 → ℝ} (hk : IsCutoff r r₂ k)
    (hA : 0 < ∫ y, k y) :
    ∃ μ : Measure (Cn 2), IsProbabilityMeasure μ ∧ (∀ᵐ ζ ∂μ, ζ ∈ closedBall 0 r₂) ∧
      (∀ a : ℂ, ‖a‖ = 1 → μ.map (fun ζ ↦ a • ζ) = μ) ∧
      (∀ S : Set (Cn 1), S.Countable → ∀ᵐ ζ ∂μ, (!₂[ζ 0] : Cn 1) ∉ S) ∧
      (∀ f : Cn 2 → ℝ, Measurable f →
        ∫ ζ, f ζ ∂μ = (∫ y, k y * f !₂[y 0, 0]) / ∫ y, k y) ∧
      (∀ f : Cn 2 → ℝ, Measurable f → Integrable (fun y ↦ k y * f !₂[y 0, 0]) →
        Integrable f μ) := by
  set A := ∫ y, k y with hAd
  have hkc : Continuous k := hk.isTest.contDiff.continuous
  have hk0 (y) : 0 ≤ k y := (hk.mem_Icc y).1
  have hki : Integrable k := hkc.integrable_of_hasCompactSupport hk.isTest.hasCompactSupport
  set g : Cn 1 → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (k y / A) with hg
  have hgm : Measurable g := (hkc.measurable.div_const _).ennreal_ofReal
  set ν : Measure (Cn 1) := volume.withDensity g with hν
  set ι : Cn 1 →L[ℂ] Cn 2 := (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).smulRight
    (EuclideanSpace.single 0 1) with hι
  have hιm : Measurable ι := ι.continuous.measurable
  have hιa (y : Cn 1) : ι y = !₂[y 0, 0] := by
    ext i
    fin_cases i <;> simp [hι]
  have hιn (y : Cn 1) : ‖ι y‖ = ‖y‖ := by simp [hι, norm_smul, EuclideanSpace.norm_eq]
  have hgt (y) : (g y).toReal = k y / A := ENNReal.toReal_ofReal (div_nonneg (hk0 y) hA.le)
  have hgtop : ∀ᵐ y : Cn 1, g y < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  refine ⟨ν.map ι, ?_, ?_, fun a ha ↦ ?_, fun S hS ↦ ?_, fun f hf ↦ ?_, fun f hf hi ↦ ?_⟩
  · refine ⟨?_⟩
    rw [Measure.map_apply hιm MeasurableSet.univ, preimage_univ, hν,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hki.div_const _)
        (ae_of_all _ fun y ↦ div_nonneg (hk0 y) hA.le),
      integral_div, ← hAd, div_self hA.ne', ENNReal.ofReal_one]
  · rw [ae_map_iff hιm.aemeasurable (p := fun ζ ↦ ζ ∈ closedBall 0 r₂)
      measurableSet_closedBall, hν, ae_withDensity_iff hgm]
    refine ae_of_all _ fun y hy ↦ ?_
    have h1 : k y ≠ 0 := fun h ↦ hy (by simp [hg, h])
    have h2 := hk.isTest.tsupport_subset (subset_tsupport _ h1)
    rw [mem_closedBall_zero_iff, hιn]
    exact (mem_ball_zero_iff.1 h2).le
  · have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha]; exact one_ne_zero)
    let e : Cn 1 ≃ₗᵢ[ℝ] Cn 1 :=
      { (LinearEquiv.smulOfNeZero ℂ (Cn 1) a ha0).restrictScalars ℝ with
        norm_map' := fun y ↦ show ‖a • y‖ = ‖y‖ by rw [norm_smul, ha, one_mul] }
    have hrot : ν.map (fun y ↦ a • y) = ν := by
      ext S hS
      have hm : Measurable fun y : Cn 1 ↦ a • y := measurable_const_smul a
      rw [Measure.map_apply hm hS, hν, withDensity_apply _ (hm hS), withDensity_apply _ hS]
      have h2 := e.measurePreserving.setLIntegral_comp_preimage_emb
        e.toHomeomorph.measurableEmbedding g S
      refine Eq.trans (lintegral_congr fun y ↦ ?_) h2
      change g y = g (a • y)
      simp only [hg, hk.circled a ha]
    have hcomp : (fun ζ : Cn 2 ↦ a • ζ) ∘ ι = ι ∘ fun y ↦ a • y :=
      funext fun y ↦ (ι.map_smul a y).symm
    rw [Measure.map_map (measurable_const_smul a) hιm, hcomp,
      ← Measure.map_map hιm (measurable_const_smul a), hrot]
  · have hπ : Continuous fun ζ : Cn 2 ↦ (!₂[ζ 0] : Cn 1) :=
      (PiLp.continuous_toLp 2 _).comp (by fun_prop)
    have hcomp (y : Cn 1) : (!₂[ι y 0] : Cn 1) = y := by
      ext i
      rw [Subsingleton.elim i 0]
      simp [hι]
    rw [ae_map_iff hιm.aemeasurable (p := fun ζ ↦ (!₂[ζ 0] : Cn 1) ∉ S)
      (hπ.measurable hS.measurableSet).compl]
    simp only [hcomp]
    exact (withDensity_absolutelyContinuous _ _).ae_le (hS.ae_notMem volume)
  · rw [integral_map hιm.aemeasurable hf.aestronglyMeasurable, hν,
      integral_withDensity_eq_integral_toReal_smul hgm hgtop, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [hgt, hιa, smul_eq_mul]
    ring
  · rw [integrable_map_measure hf.aestronglyMeasurable hιm.aemeasurable, hν,
      integrable_withDensity_iff hgm hgtop]
    refine (hi.div_const A).congr (ae_of_all _ fun y ↦ ?_)
    simp only [Function.comp_apply, hgt, hιa]
    ring

/-- The average of `φ` over a disc in the first variable is close to `φ`. -/
private theorem avg_line_le {m M r r₂ : ℝ} {φ : Cn 2 → ℝ} (hφ : IsWeight m M φ)
    (hφ2 : ContDiff ℝ 2 φ) (hM : 0 ≤ M) {k : Cn 1 → ℝ} (hk : IsCutoff r r₂ k) (x : Cn 2) :
    ∫ y, k y * φ (x + !₂[y 0, 0]) ≤ (φ x + M * r₂ ^ 2) * ∫ y, k y := by
  have hb := ((isWeight_iff_of_contDiff hφ2).1 hφ).2
  set ι : Cn 1 →L[ℂ] Cn 2 := (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).smulRight
    (EuclideanSpace.single 0 1) with hι
  have hιa (y : Cn 1) : !₂[y 0, 0] = ι y := by
    ext i
    fin_cases i <;> simp [hι]
  have hιn (y : Cn 1) : ‖ι y‖ = ‖y‖ := by simp [hι, norm_smul, EuclideanSpace.norm_eq]
  set ψ : Cn 1 → ℝ := fun y ↦ φ (x + ι y) with hψd
  have hψ2 : ContDiff ℝ 2 ψ := hφ2.comp (contDiff_const.add (ι.restrictScalars ℝ).contDiff)
  have hψ : IsWeight m M ψ := by
    refine (isWeight_iff_of_contDiff hψ2).2 ⟨hφ.pos, fun y v ↦ ?_⟩
    have han : AnalyticAt ℂ (fun y ↦ x + ι y) y := analyticAt_const.add (ι.analyticAt y)
    rw [hψd, levi_comp_analyticAt hφ2.contDiffAt han, fderiv_const_add, ι.fderiv, ← hιn]
    exact hb _ _
  have h := (abs_le.1 (hψ.abs_avg_sub_le hM hk 0)).2
  have h0 : ψ 0 = φ x := by simp [hψd]
  have h1 : avg k ψ 0 = ∫ y, k y * φ (x + !₂[y 0, 0]) := by
    simp only [avg, zero_add, hψd, ← hιa]
  rw [h0, h1] at h
  linarith

/-- The Levi form of the average of `log |σ(x₀)|` in the first variable. -/
private theorem levi_avg_line {δ r r₂ : ℝ} {σ : ℂ → ℂ} {Γ : Set ℂ} (hΓ : IsSeparated δ Γ)
    (hσ : Differentiable ℂ σ) (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ) (h1 : ∀ z ∈ Γ, deriv σ z ≠ 0)
    {k : Cn 1 → ℝ} (hk : IsCutoff r r₂ k)
    (hu : LocallyIntegrable fun y : Cn 1 ↦ Real.log ‖σ (y 0)‖) (z v : Cn 1) :
    Real.pi / 2 * ‖v‖ ^ 2 * count Γ (z 0) r ≤
      levi (avg k fun y : Cn 1 ↦ Real.log ‖σ (y 0)‖) z v := by
  classical
  have hku : IsTest univ k := ⟨hk.isTest.contDiff, hk.isTest.hasCompactSupport, subset_univ _⟩
  have hχ : IsTest univ (fun y ↦ k (y - z)) :=
    ⟨hk.isTest.contDiff.comp (contDiff_id.sub contDiff_const),
      hk.isTest.hasCompactSupport.comp_homeomorph (Homeomorph.subRight z), subset_univ _⟩
  rw [levi_avg hku hu, integral_log_norm_mul_levi_one hΓ hσ h0 h1 hχ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hdist (a : ℂ) : ‖(!₂[a] : Cn 1) - z‖ = dist a (z 0) := by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  have hfin (t : ℝ) : (Γ ∩ ball (z 0) t).Finite :=
    (hΓ.finite_inter (isCompact_closedBall (z 0) t)).subset
      (inter_subset_inter_right _ ball_subset_closedBall)
  set F := (hfin r).toFinset with hF
  set f : Γ → ℝ := fun γ ↦ k ((WithLp.toLp 2 ![(γ : ℂ)] : Cn 1) - z)
  have hsupp : (Function.support f).Finite := by
    refine ((hfin r₂).preimage Subtype.val_injective.injOn).subset fun γ hγ ↦ ⟨γ.property, ?_⟩
    have h2 := hk.isTest.tsupport_subset (subset_tsupport _ hγ)
    rwa [mem_ball_zero_iff, hdist] at h2
  have hmemF (a) (ha : a ∈ F) : a ∈ Γ ∧ dist a (z 0) < r := by
    rwa [hF, Finite.mem_toFinset] at ha
  have hsub : ∑ γ ∈ F.subtype (· ∈ Γ), f γ = F.card := by
    have h2 : ∀ γ ∈ F.subtype (· ∈ Γ), f γ = 1 := fun γ hγ ↦ by
      refine hk.eq_one _ ?_
      rw [mem_closedBall_zero_iff, hdist]
      exact (hmemF _ (Finset.mem_subtype.1 hγ)).2.le
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_one, Finset.card_subtype,
      Finset.filter_true_of_mem fun a ha ↦ (hmemF a ha).1]
  rw [count, ncard_eq_toFinset_card _ (hfin r), ← hF, ← hsub]
  exact (summable_of_hasFiniteSupport hsupp).sum_le_tsum _ fun γ _ ↦ (hk.mem_Icc _).1

/-- The integral of a cut-off on `ℂ¹` is at most the area of the disc. -/
private theorem integral_cutoff_le {r r₂ : ℝ} {k : Cn 1 → ℝ} (hk : IsCutoff r r₂ k)
    (hr₂0 : 0 < r₂) : ∫ y, k y ≤ Real.pi * r₂ ^ 2 := by
  set A := ∫ y, k y with hAd
  have hvol : volume (ball (0 : Cn 1) r₂) = ENNReal.ofReal (Real.pi * r₂ ^ 2) := by
    have hpre : (fun z : ℂ ↦ (!₂[z] : Cn 1)) ⁻¹' ball 0 r₂ = ball 0 r₂ := by
      ext z
      simp [EuclideanSpace.norm_eq, Real.sqrt_sq (norm_nonneg _)]
    rw [← measurePreserving_cn_one.measure_preimage measurableSet_ball.nullMeasurableSet,
      hpre, Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_pow hr₂0.le, mul_comm]
    congr 1
    exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm
  have hki : Integrable k :=
    hk.isTest.contDiff.continuous.integrable_of_hasCompactSupport hk.isTest.hasCompactSupport
  have h2 : A ≤ volume.real (ball (0 : Cn 1) r₂) := by
    rw [hAd, ← integral_indicator_one measurableSet_ball]
    refine integral_mono hki ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator
      measurableSet_ball) fun y ↦ ?_
    by_cases hy : y ∈ ball (0 : Cn 1) r₂
    · rw [indicator_of_mem hy]
      exact (hk.mem_Icc y).2
    · rw [indicator_of_notMem hy,
        image_eq_zero_of_notMem_tsupport fun h ↦ hy (hk.isTest.tsupport_subset h)]
  rwa [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)] at h2
/-- The minimal direction of the Levi form of the weight witnesses the domination. -/
private theorem exists_direction {m M c r r₂ N : ℝ} {φ Λ : Cn 2 → ℝ} {z : Cn 2} (hc : 0 < c)
    (hr : 0 < r) (hr₂0 : 0 < r₂) (hsq : r₂ ^ 2 * (1 + c / 2) = r ^ 2 * (1 + c))
    (hφ : IsWeight m M φ) (hφ2 : ContDiff ℝ 2 φ)
    (h10 : (1 + c) * (leviMatrix φ z).det.re ≤ N / (2 * r ^ 2) * (leviMatrix φ z 1 1).re)
    (hΛ : ∀ v : Cn 2, N / (2 * r₂ ^ 2) * ‖v 0‖ ^ 2 ≤ levi Λ z v) :
    ∃ v : Cn 2, ‖v‖ = 1 ∧ levi φ z v + c / 2 * (m / (1 + (M / m) ^ 2)) ≤ levi Λ z v := by
  obtain ⟨hH, hS, -, w, hw0, hwn, hwl⟩ := levi_schur hφ hφ2 z
  set q := (leviMatrix φ z 1 1).re
  set S := (leviMatrix φ z).det.re / q with hSd
  have hm0 : 0 < m := hφ.pos
  have hq : 0 < q := hm0.trans_le hH.1
  have hw1 : 1 ≤ ‖w‖ := by
    have := PiLp.norm_apply_le w 0
    rwa [hw0, norm_one] at this
  have hw : 0 < ‖w‖ := one_pos.trans_le hw1
  set v : Cn 2 := (‖w‖⁻¹ : ℂ) • w with hv
  have hnv : ‖(‖w‖⁻¹ : ℂ)‖ = ‖w‖⁻¹ := by simp
  have hv0 : ‖v 0‖ = ‖w‖⁻¹ := by simp [hv, hw0]
  refine ⟨v, by rw [hv, norm_smul, hnv, inv_mul_cancel₀ hw.ne'], ?_⟩
  have hφv : levi φ z v = S * (‖w‖⁻¹) ^ 2 := by
    rw [hv, levi_smul hφ2.contDiffAt, hnv, hwl, mul_comm]
  have hΛv := hΛ v
  rw [hv0] at hΛv
  have h3 : (1 + c) * S ≤ N / (2 * r ^ 2) := by
    rw [hSd, ← mul_div_assoc, div_le_iff₀ hq]
    exact h10
  have h4 : (1 + c / 2) * S ≤ N / (2 * r₂ ^ 2) := by
    rw [le_div_iff₀ (by positivity)] at h3 ⊢
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 1 + c)
    have : (1 + c / 2) * S * (2 * r₂ ^ 2) * (1 + c) =
        (1 + c) * S * (2 * r ^ 2) * (1 + c) := by
      linear_combination 2 * S * (1 + c) * hsq
    rw [this]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have h5 : c / 2 * (m / (1 + (M / m) ^ 2)) ≤ c / 2 * S * (‖w‖⁻¹) ^ 2 := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_eq_mul_inv, inv_pow]
    exact mul_le_mul hS (inv_anti₀ (pow_pos hw 2) hwn) (by positivity) (hm0.le.trans hS)
  have h6 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (‖w‖⁻¹))
  linarith

/-- A radius `r₂ > r` for which passing from discs of radius `r` to discs of radius `r₂` costs
half of the gap `c`. -/
private theorem exists_larger_radius {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∃ r₂, r < r₂ ∧ r₂ ^ 2 * (1 + c / 2) = r ^ 2 * (1 + c) := by
  refine ⟨r * Real.sqrt ((1 + c) / (1 + c / 2)), lt_mul_of_one_lt_right hr ?_, ?_⟩
  · rw [Real.lt_sqrt zero_le_one, one_pow, one_lt_div (by linarith)]
    linarith
  · rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp

/-- Condition (10) gives the domination hypothesis of Theorem 2, with the average of
`log |T|` in the first variable only. -/
theorem exists_isDominating_lines {m M c r : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hc : 0 < c)
    (hr : 0 < r) :
    ∃ c' C ρ : ℝ, 0 < c' ∧ ∀ (φ : Cn 2 → ℝ) (σ : ℂ → ℂ) (Γ : Set ℂ) (δ : ℝ), IsWeight m M φ →
      ContDiff ℝ 2 φ → IsSeparated δ Γ → Differentiable ℂ σ → (∀ z, σ z = 0 ↔ z ∈ Γ) →
      (∀ z ∈ Γ, deriv σ z ≠ 0) →
      (∀ x : Cn 2, (1 + c) * (leviMatrix φ x).det.re ≤
        count Γ (x 0) r / (2 * r ^ 2) * (leviMatrix φ x 1 1).re) →
      ∃ (Λ : Cn 2 → ℝ) (μ : Measure (Cn 2)),
        IsDominating c' C ρ (fun x : Cn 2 ↦ σ (x 0)) φ Λ μ := by
  obtain ⟨r₂, hrr, hsq⟩ := exists_larger_radius hc hr
  have hr₂0 : 0 < r₂ := hr.trans hrr
  obtain ⟨k, hk⟩ := exists_isCutoff 1 hr hrr
  set A := ∫ y, k y with hAd
  have hA : 0 < A := hk.integral_pos hr
  have hAle : A ≤ Real.pi * r₂ ^ 2 := integral_cutoff_le hk hr₂0
  refine ⟨c / 2 * (m / (1 + (M / m) ^ 2)), M * r₂ ^ 2, r₂, by positivity,
    fun φ σ Γ δ hφ hφ2 hΓ hσ h0 h1 h10 ↦ ?_⟩
  obtain ⟨μ, hμ, hae, hcirc, hnot, hint, hinteg⟩ := exists_line_measure hk hA
  set u : Cn 1 → ℝ := fun y ↦ Real.log ‖σ (y 0)‖ with hud
  set T : Cn 2 → ℂ := fun x ↦ σ (x 0) with hTd
  have hcoord2 : Continuous fun x : Cn 2 ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous
  have hσ1 : ∃ a, σ a ≠ 0 := by
    by_contra h
    push Not at h
    have h3 : deriv σ 0 = 0 := by rw [show σ = fun _ ↦ (0 : ℂ) from funext h, deriv_const]
    exact h1 0 ((h0 0).1 (h 0)) h3
  have hu : LocallyIntegrable u := by
    refine locallyIntegrable_log_norm (F := fun y : Cn 1 ↦ σ (y 0))
      (hσ.comp (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).differentiable) ?_
    obtain ⟨a, ha⟩ := hσ1
    exact ⟨!₂[a], by simpa using ha⟩
  set π₁ : Cn 2 →L[ℂ] Cn 1 := (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).smulRight
    (EuclideanSpace.single 0 1) with hπ
  have hπ0 (x : Cn 2) : π₁ x 0 = x 0 := by simp [hπ]
  have hπn (x : Cn 2) : ‖π₁ x‖ = ‖x 0‖ := by simp [hπ, norm_smul]
  have hTm (x : Cn 2) : Measurable fun ζ : Cn 2 ↦ Real.log ‖T (x + ζ)‖ :=
    Real.measurable_log.comp
      (hσ.continuous.comp (hcoord2.comp (continuous_const.add continuous_id))).norm.measurable
  have hTu (x : Cn 2) (y : Cn 1) :
      Real.log ‖T (x + !₂[y 0, 0])‖ = u (π₁ x + y) := by
    simp [hTd, hud, hπ0]
  have hkc : Continuous k := hk.isTest.contDiff.continuous
  have hΛ (x : Cn 2) : ∫ ζ, Real.log ‖T (x + ζ)‖ ∂μ = A⁻¹ * avg k u (π₁ x) := by
    rw [hint _ (hTm x), inv_mul_eq_div]
    simp only [hTu, avg, ← hAd]
  have hku : IsTest univ k := ⟨hk.isTest.contDiff, hk.isTest.hasCompactSupport, subset_univ _⟩
  have hG : ContDiff ℝ 2 (avg k u) :=
    (contDiff_avg hku hu).of_le (WithTop.coe_le_coe.2 le_top)
  have hGπ : ContDiff ℝ 2 fun x ↦ avg k u (π₁ x) := hG.comp (π₁.restrictScalars ℝ).contDiff
  refine ⟨fun x ↦ A⁻¹ * avg k u (π₁ x), μ,
    { contDiff_weight := hφ2
      contDiff_log := contDiff_const.mul hGπ
      pos := by
        have := hφ.pos
        positivity
      isProbabilityMeasure := hμ
      ae_mem := hae
      circled := hcirc
      ae_ne_zero := fun z ↦ ?_
      integrable := fun z ↦ ?_
      eq_integral := fun z ↦ (hΛ z).symm
      integral_le := fun z ↦ ?_
      exists_levi := fun z ↦ ?_ }⟩
  · have hS : {y : Cn 1 | z 0 + y 0 ∈ Γ}.Countable := by
      refine hΓ.countable.preimage (f := fun y : Cn 1 ↦ z 0 + y 0) fun a b h ↦ ?_
      ext i
      rw [Subsingleton.elim i 0]
      exact add_left_cancel h
    filter_upwards [hnot _ hS] with ζ hζ h
    exact hζ (by simpa using (h0 _).1 h)
  · refine hinteg _ (hTm z) ?_
    simp only [hTu]
    have hmp := measurePreserving_add_left (volume : Measure (Cn 1)) (π₁ z)
    have h2 : LocallyIntegrable fun y ↦ u (π₁ z + y) := by
      have h3 := hu
      rw [← hmp.map_eq] at h3
      exact (locallyIntegrable_map_homeomorph (Homeomorph.addLeft (π₁ z))).1 h3
    exact h2.integrable_smul_left_of_hasCompactSupport hkc hk.isTest.hasCompactSupport
  · have hM : 0 ≤ M := hM
    have hφm : Measurable fun ζ : Cn 2 ↦ φ (z + ζ) :=
      (hφ2.continuous.comp (continuous_const.add continuous_id)).measurable
    rw [hint _ hφm, ← hAd, div_le_iff₀ hA]
    exact avg_line_le hφ hφ2 hM hk z
  · have h2 := exists_direction hc hr hr₂0 hsq hφ hφ2 (z := z) (h10 z)
      (Λ := fun x ↦ A⁻¹ * avg k u (π₁ x)) ?_
    · exact h2
    intro v
    have han : AnalyticAt ℂ (fun x ↦ π₁ x) z := π₁.analyticAt z
    rw [levi_const_mul _ hGπ.contDiffAt, levi_comp_analyticAt hG.contDiffAt han, π₁.fderiv]
    have h2 := levi_avg_line hΓ hσ h0 h1 hk hu (π₁ z) (π₁ v)
    rw [hπn, hπ0] at h2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hA.le))
    rw [inv_mul_eq_div, le_div_iff₀ hA, count]
    refine le_trans (mul_le_mul_of_nonneg_left hAle (by positivity)) (le_of_eq ?_)
    field_simp

end FH
