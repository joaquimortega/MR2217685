/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.FlatMass

/-!
# Convergence of `log |f_k|`

If entire functions `f_k` converge locally uniformly to `F ≢ 0`, then `log |f_k| → log |F|` weakly.
The proof uses only the submean inequality: an upper bound and dominated convergence give one
inequality, and the averages of `log |f_k|` over small balls give the other one.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff Pointwise

public section

namespace FH

variable {n : ℕ} {f : ℕ → Cn n → ℂ} {F : Cn n → ℂ}

private lemma eventually_log_le (h : TendstoLocallyUniformly f F atTop) (hF : Continuous F)
    (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ x ∈ ball (0 : Cn n) R, Real.log ‖f k x‖ ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Cn n) R).exists_bound_of_continuousOn
    hF.continuousOn
  have hu := (tendstoLocallyUniformly_iff_forall_isCompact.1 h) _ (isCompact_closedBall 0 R)
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hu) 1 one_pos] with k hk x hx
  have hx' := ball_subset_closedBall hx
  have h1 := hk x hx'
  rw [dist_comm, dist_eq_norm] at h1
  refine (Real.log_le_self (norm_nonneg _)).trans ?_
  linarith [norm_le_norm_add_norm_sub' (f k x) (F x), hB x hx', le_max_left B 0]

private lemma tendsto_log_norm (h : TendstoLocallyUniformly f F atTop) {x : Cn n} (hx : F x ≠ 0) :
    Tendsto (fun k ↦ Real.log ‖f k x‖) atTop (𝓝 (Real.log ‖F x‖)) :=
  ((tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ x)).norm.log (norm_ne_zero_iff.2 hx)

private lemma eventually_ne_zero (h : TendstoLocallyUniformly f F atTop) {x : Cn n}
    (hx : F x ≠ 0) : ∀ᶠ k in atTop, f k x ≠ 0 :=
  ((tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ x)).eventually_ne hx

private lemma integral_abs_le_of_submean {u : Cn n → ℝ} (hu : LocallyIntegrable u) {z : Cn n}
    {R C : ℝ} (hC : 0 ≤ C) {k : Cn n → ℝ} {r : ℝ} (hk : IsCutoff (R + ‖z‖ + 1) r k)
    (hle : ∀ ζ ∈ ball (0 : Cn n) r, u (z + ζ) ≤ C)
    (hsub : u z * ∫ ζ, k ζ ≤ ∫ ζ, k ζ * u (z + ζ)) :
    ∫ x in ball (0 : Cn n) R, |u x|
      ≤ (C - u z) * (∫ ζ, k ζ) + C * volume.real (ball (0 : Cn n) R) := by
  have hki : Integrable k := hk.isTest.integrable
  have hku := hk.isTest.integrable_mul_comp_add_of_locallyIntegrable hu z
  set g : Cn n → ℝ := fun ζ ↦ k ζ * (C - u (z + ζ)) with hg
  have hgi : Integrable g := by
    simp only [hg, mul_sub]
    exact (hki.mul_const C).sub hku
  have hg0 (ζ : Cn n) : 0 ≤ g ζ := by
    rcases eq_or_ne (k ζ) 0 with h | h
    · simp [hg, h]
    · have := hk.norm_lt_of_ne_zero h
      exact mul_nonneg (hk.mem_Icc ζ).1 (sub_nonneg.2 (hle ζ (mem_ball_zero_iff.2 this)))
  have hint : ∫ ζ, g ζ = C * (∫ ζ, k ζ) - ∫ ζ, k ζ * u (z + ζ) := by
    simp only [hg, mul_sub]
    rw [integral_sub (hki.mul_const C) hku, integral_mul_const, mul_comm]
  have hball : ∫ x in ball (0 : Cn n) R, (C - u x) ≤ ∫ ζ, g ζ := by
    rw [← integral_sub_right_eq_self g z, ← integral_indicator measurableSet_ball]
    refine integral_mono ?_ (hgi.comp_sub_right z) fun x ↦ ?_
    · exact ((integrableOn_const measure_ball_lt_top.ne).sub
        ((hu.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set
          ball_subset_closedBall)).integrable_indicator measurableSet_ball
    · by_cases hx : x ∈ ball (0 : Cn n) R
      swap
      · rw [indicator_of_notMem hx]
        exact hg0 _
      rw [indicator_of_mem hx]
      rw [mem_ball_zero_iff] at hx
      have h1 : k (x - z) = 1 := hk.eq_one _ (mem_closedBall_zero_iff.2
        ((norm_sub_le _ _).trans (by linarith)))
      have h2 : g (x - z) = C - u x := by simp only [hg, h1, one_mul, add_sub_cancel]
      exact h2.ge
  have hui : IntegrableOn u (ball 0 R) :=
    (hu.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hci : IntegrableOn (fun _ : Cn n ↦ C) (ball 0 R) := integrableOn_const measure_ball_lt_top.ne
  have habs : ∫ x in ball (0 : Cn n) R, |u x|
      ≤ ∫ x in ball (0 : Cn n) R, ((C - u x) + C) := by
    refine setIntegral_mono_on hui.abs ((hci.sub hui).add hci) measurableSet_ball fun x hx ↦ ?_
    have hxz : x - z ∈ ball (0 : Cn n) r := by
      rw [mem_ball_zero_iff] at hx ⊢
      have h1 : ‖x - z‖ ≤ R + ‖z‖ + 1 := (norm_sub_le _ _).trans (by linarith)
      refine hk.norm_lt_of_ne_zero ?_
      rw [hk.eq_one _ (mem_closedBall_zero_iff.2 h1)]
      exact one_ne_zero
    have h2 := hle _ hxz
    rw [add_sub_cancel] at h2
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hsplit : ∫ x in ball (0 : Cn n) R, ((C - u x) + C)
      = (∫ x in ball (0 : Cn n) R, (C - u x)) + ∫ _ in ball (0 : Cn n) R, C :=
    integral_add (hci.sub hui) hci
  rw [hsplit, setIntegral_const, smul_eq_mul, mul_comm (volume.real _)] at habs
  linarith

private lemma eventually_integral_abs_le (hf : ∀ k, Differentiable ℂ (f k))
    (hF : Differentiable ℂ F) (h0 : ∃ z, F z ≠ 0) (h : TendstoLocallyUniformly f F atTop) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop, LocallyIntegrable (fun x ↦ Real.log ‖f k x‖) ∧
      ∫ x in ball (0 : Cn n) R, |Real.log ‖f k x‖| ≤ M := by
  obtain ⟨z, hz⟩ := h0
  set ρ := |R| + ‖z‖ + 1
  obtain ⟨κ, hκ⟩ := exists_isCutoff n (r₁ := ρ) (r₂ := ρ + 1) (by positivity) (by linarith)
  have hκ' : IsCutoff (|R| + ‖z‖ + 1) (ρ + 1) κ := hκ
  obtain ⟨C, hC, hle⟩ := eventually_log_le h hF.continuous (‖z‖ + ρ + 1)
  set K := ∫ ζ, κ ζ
  have hK : 0 ≤ K := integral_nonneg fun ζ ↦ (hκ.mem_Icc ζ).1
  refine ⟨max ((C - Real.log ‖F z‖ + 1) * K + C * volume.real (ball (0 : Cn n) |R|)) 0,
    le_max_right _ _, ?_⟩
  have hlow := (tendsto_log_norm h hz).eventually
    (eventually_gt_nhds (sub_one_lt (Real.log ‖F z‖)))
  filter_upwards [hle, hlow, eventually_ne_zero h hz] with k hk hkz hkne
  have hui := locallyIntegrable_log_norm (hf k) ⟨z, hkne⟩
  refine ⟨hui, le_trans ?_ (le_max_left _ _)⟩
  have hsub := log_norm_mul_integral_le (hf k) hkne hκ.isCircledKernel
  have hb := integral_abs_le_of_submean (R := |R|) hui hC hκ' (fun ζ hζ ↦ hk _ (by
    rw [mem_ball_zero_iff] at hζ ⊢
    exact (norm_add_le _ _).trans_lt (by linarith))) hsub
  have hmono : ∫ x in ball (0 : Cn n) R, |Real.log ‖f k x‖|
      ≤ ∫ x in ball (0 : Cn n) |R|, |Real.log ‖f k x‖| :=
    setIntegral_mono_set ((hui.integrableOn_isCompact (isCompact_closedBall 0 |R|)).mono_set
      ball_subset_closedBall).abs (ae_of_all _ fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun x hx ↦ ball_subset_ball (le_abs_self R) hx)
  refine (hmono.trans hb).trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ hK) _)
  linarith

/-! ### Averages -/

private lemma integral_avg_mul {κ u g : Cn n → ℝ} (hκ : Continuous κ) (hκc : HasCompactSupport κ)
    (heven : ∀ ζ, κ (-ζ) = κ ζ) (hu : LocallyIntegrable u) (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    ∫ x, avg κ u x * g x = ∫ y, u y * avg κ g y := by
  obtain ⟨B, hB⟩ := hκ.bounded_above_of_compact_support hκc
  set S := tsupport g + tsupport κ
  have hSc : IsCompact S := IsCompact.add hgc hκc
  have hint : Integrable (Function.uncurry fun x y ↦ κ (y - x) * u y * g x)
      (volume.prod volume) := by
    have hv : Integrable (S.indicator fun y ↦ |u y|) :=
      IntegrableOn.integrable_indicator (hu.integrableOn_isCompact hSc).abs hSc.measurableSet
    have hgi : Integrable fun x ↦ |g x| := (hg.integrable_of_hasCompactSupport hgc).abs
    refine ((hgi.mul_prod hv).const_mul B).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · exact ((hκ.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable.mul
        hu.aestronglyMeasurable.comp_snd).mul (hg.comp continuous_fst).aestronglyMeasurable
    · obtain ⟨x, y⟩ := p
      simp only [Function.uncurry_apply_pair, norm_mul]
      by_cases h1 : g x = 0
      · simp [h1]
      by_cases h2 : κ (y - x) = 0
      · simp only [h2, norm_zero, zero_mul]
        exact mul_nonneg ((norm_nonneg _).trans (hB 0))
          (mul_nonneg (abs_nonneg _) (indicator_nonneg (fun _ _ ↦ abs_nonneg _) _))
      have hy : y ∈ S := by
        have := Set.add_mem_add (subset_tsupport g h1) (subset_tsupport κ h2)
        rwa [add_sub_cancel] at this
      rw [indicator_of_mem hy, Real.norm_eq_abs (u y), Real.norm_eq_abs (g x)]
      calc ‖κ (y - x)‖ * |u y| * |g x| ≤ B * |u y| * |g x| := by
            gcongr
            exact hB _
        _ = B * (|g x| * |u y|) := by ring
  have h1 (x : Cn n) : avg κ u x * g x = ∫ y, κ (y - x) * u y * g x := by
    rw [integral_mul_const, avg, ← integral_sub_right_eq_self (fun ζ ↦ κ ζ * u (x + ζ)) x]
    simp
  have h2 (y : Cn n) : u y * avg κ g y = ∫ x, κ (y - x) * u y * g x := by
    rw [avg, ← integral_sub_right_eq_self (fun ζ ↦ κ ζ * g (y + ζ)) y, ← integral_const_mul]
    congr 1 with x
    rw [add_sub_cancel, ← neg_sub y x, heven]
    ring
  simp only [h1, h2]
  exact integral_integral_swap hint

private lemma abs_avg_sub_le_of_dist {κ g : Cn n → ℝ} {δ η : ℝ} (hκ : IsCutoff (δ / 2) δ κ)
    (hg : Continuous g) (h : ∀ a b : Cn n, dist a b < δ → |g a - g b| ≤ η) (y : Cn n) :
    |avg κ g y - g y * ∫ ζ, κ ζ| ≤ η * ∫ ζ, κ ζ := by
  have hki : Integrable κ := hκ.isTest.integrable
  have hkg := hκ.isTest.integrable_mul_comp_add hg y
  have hrw : avg κ g y - g y * ∫ ζ, κ ζ = ∫ ζ, κ ζ * (g (y + ζ) - g y) := by
    rw [avg, ← integral_const_mul, ← integral_sub hkg (hki.const_mul _)]
    congr 1 with ζ
    ring
  rw [hrw, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hki.const_mul η) (ae_of_all _ fun ζ ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (hκ.mem_Icc ζ).1, mul_comm]
  rcases eq_or_ne (κ ζ) 0 with h0 | h0
  · simp [h0]
  refine mul_le_mul_of_nonneg_right (h _ _ ?_) (hκ.mem_Icc ζ).1
  rw [dist_eq_norm, add_sub_cancel_left]
  exact hκ.norm_lt_of_ne_zero h0

private lemma abs_avg_le_setIntegral {κ u : Cn n → ℝ} {δ R : ℝ} (hκ : IsCutoff (δ / 2) δ κ)
    (hu : LocallyIntegrable u) (hδ : δ ≤ 1) {x : Cn n} (hx : x ∈ ball (0 : Cn n) R) :
    |avg κ u x| ≤ ∫ y in ball (0 : Cn n) (R + 1), |u y| := by
  have hui : IntegrableOn (fun y ↦ |u y|) (ball 0 (R + 1)) :=
    ((hu.integrableOn_isCompact (isCompact_closedBall 0 (R + 1))).mono_set
      ball_subset_closedBall).abs
  rw [avg, ← integral_sub_right_eq_self (fun ζ ↦ κ ζ * u (x + ζ)) x,
    ← integral_indicator measurableSet_ball, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (IntegrableOn.integrable_indicator hui measurableSet_ball)
    (ae_of_all _ fun y ↦ ?_)
  rw [add_sub_cancel, norm_mul, Real.norm_of_nonneg (hκ.mem_Icc _).1, Real.norm_eq_abs]
  rcases eq_or_ne (κ (y - x)) 0 with h0 | h0
  · rw [h0, zero_mul]
    exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
  have hy : y ∈ ball (0 : Cn n) (R + 1) := by
    have h1 := hκ.norm_lt_of_ne_zero h0
    rw [mem_ball_zero_iff] at hx ⊢
    linarith [norm_le_norm_add_norm_sub' y x]
  rw [indicator_of_mem hy]
  exact mul_le_of_le_one_left (abs_nonneg _) (hκ.mem_Icc _).2

/-! ### The two inequalities -/

private lemma eventually_integral_mul_le (hf : ∀ k, Differentiable ℂ (f k))
    (hF : Differentiable ℂ F) (h0 : ∃ z, F z ≠ 0) (h : TendstoLocallyUniformly f F atTop)
    {g : Cn n → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) (hg0 : ∀ x, 0 ≤ g x)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∫ x, Real.log ‖f k x‖ * g x ≤ (∫ x, Real.log ‖F x‖ * g x) + η := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_ball 0
  obtain ⟨C, hC, hle⟩ := eventually_log_le h hF.continuous R
  obtain ⟨M, -, hM⟩ := eventually_integral_abs_le hf hF h0 h R
  set u : Cn n → ℝ := fun x ↦ Real.log ‖F x‖ with hu
  set v : ℕ → Cn n → ℝ := fun k x ↦ Real.log ‖f k x‖ with hv
  have hui : LocallyIntegrable u := locallyIntegrable_log_norm hF h0
  have hug : Integrable fun x ↦ u x * g x :=
    hui.integrable_smul_right_of_hasCompactSupport hg hgc
  have hae : ∀ᵐ x : Cn n, F x ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1 (volume_zeroSet hF h0)
  have hlim : Tendsto (fun k ↦ ∫ x, max (v k x - u x) 0 * g x) atTop (𝓝 (∫ _ : Cn n, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ (C + |u x|) * g x) ?_ ?_ ?_ ?_
    · filter_upwards [hM] with k hk
      exact ((hk.1.aestronglyMeasurable.sub hui.aestronglyMeasurable).sup
        aestronglyMeasurable_const).mul hg.aestronglyMeasurable
    · filter_upwards [hle] with k hk
      refine ae_of_all _ fun x ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg (hg0 x), Real.norm_of_nonneg (le_max_right _ _)]
      by_cases hx : x ∈ tsupport g
      · refine mul_le_mul_of_nonneg_right (max_le ?_ (by positivity)) (hg0 x)
        have := hk x (hR hx)
        linarith [neg_le_abs (u x)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · have h1 : Integrable fun x ↦ C * g x :=
        (hg.integrable_of_hasCompactSupport hgc).const_mul C
      refine (h1.add hug.abs).congr (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.add_apply, abs_mul, abs_of_nonneg (hg0 x)]
      ring
    · filter_upwards [hae] with x hx
      have := (((tendsto_log_norm h hx).sub_const (u x)).max
        (tendsto_const_nhds (x := (0 : ℝ)))).mul_const (g x)
      simpa [hu, hv] using this
  rw [integral_zero] at hlim
  filter_upwards [hM, hlim.eventually (eventually_le_nhds hη)] with k hk hkη
  have hvg : Integrable fun x ↦ v k x * g x :=
    hk.1.integrable_smul_right_of_hasCompactSupport hg hgc
  have hmg : Integrable fun x ↦ max (v k x - u x) 0 * g x := by
    refine (hvg.sub hug).pos_part.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply]
    rw [max_mul_of_nonneg _ _ (hg0 x), zero_mul, sub_mul]
  have : ∫ x, v k x * g x ≤ ∫ x, (u x * g x + max (v k x - u x) 0 * g x) := by
    refine integral_mono hvg (hug.add hmg) fun x ↦ ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [le_max_left (v k x - u x) 0]) (hg0 x)
  rw [integral_add hug hmg] at this
  linarith

private lemma tendsto_integral_min_avg (hf : ∀ k, Differentiable ℂ (f k))
    (hF : Differentiable ℂ F) (h0 : ∃ z, F z ≠ 0) (h : TendstoLocallyUniformly f F atTop)
    {g : Cn n → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) (hg0 : ∀ x, 0 ≤ g x)
    {R δ M : ℝ} (hR : tsupport g ⊆ ball 0 R) (hδ0 : 0 < δ) (hδ : δ ≤ 1) {κ : Cn n → ℝ}
    (hκ : IsCutoff (δ / 2) δ κ)
    (hM : ∀ᶠ k in atTop, LocallyIntegrable (fun x ↦ Real.log ‖f k x‖) ∧
      ∫ x in ball (0 : Cn n) (R + 1), |Real.log ‖f k x‖| ≤ M) :
    Tendsto (fun k ↦ ∫ x, min (avg κ (fun y ↦ Real.log ‖f k y‖) x / (∫ ζ, κ ζ)
      - Real.log ‖F x‖) 0 * g x) atTop (𝓝 0) := by
  set K := ∫ ζ, κ ζ
  have hK : 0 < K := hκ.integral_pos (by positivity)
  set u : Cn n → ℝ := fun x ↦ Real.log ‖F x‖ with hu
  have hui : LocallyIntegrable u := locallyIntegrable_log_norm hF h0
  have hae : ∀ᵐ x : Cn n, F x ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1 (volume_zeroSet hF h0)
  suffices Tendsto (fun k ↦ ∫ x, min (avg κ (fun y ↦ Real.log ‖f k y‖) x / K - u x) 0 * g x)
      atTop (𝓝 (∫ _ : Cn n, (0 : ℝ))) by rwa [integral_zero] at this
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ (M / K + |u x|) * g x)
    ?_ ?_ ?_ ?_
  · filter_upwards [hM] with k hk
    have hcont := (contDiff_avg hκ.isTest.to_univ hk.1).continuous
    exact (((hcont.div_const K).aestronglyMeasurable.sub hui.aestronglyMeasurable).inf
      aestronglyMeasurable_const).mul hg.aestronglyMeasurable
  · filter_upwards [hM] with k hk
    refine ae_of_all _ fun x ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (hg0 x)]
    by_cases hx : x ∈ tsupport g
    · refine mul_le_mul_of_nonneg_right ?_ (hg0 x)
      have h1 := (abs_avg_le_setIntegral hκ hk.1 hδ (hR hx)).trans hk.2
      have h2 : |avg κ (fun y ↦ Real.log ‖f k y‖) x / K| ≤ M / K := by
        rw [abs_div, abs_of_pos hK]
        exact div_le_div_of_nonneg_right h1 hK.le
      rw [Real.norm_eq_abs]
      refine (abs_min_le_max_abs_abs).trans (max_le ?_ ?_)
      · exact (abs_sub _ _).trans (add_le_add_left h2 _)
      · rw [abs_zero]
        exact add_nonneg ((abs_nonneg _).trans h2) (abs_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · have h1 : Integrable fun x ↦ M / K * g x :=
      (hg.integrable_of_hasCompactSupport hgc).const_mul _
    have h2 : Integrable fun x ↦ u x * g x :=
      hui.integrable_smul_right_of_hasCompactSupport hg hgc
    refine (h1.add h2.abs).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, abs_mul, abs_of_nonneg (hg0 x)]
    ring
  · filter_upwards [hae] with x hx
    have hlow : Tendsto (fun k ↦ min (Real.log ‖f k x‖ - u x) 0) atTop (𝓝 0) := by
      simpa [hu] using ((tendsto_log_norm h hx).sub_const (u x)).min
        (tendsto_const_nhds (x := (0 : ℝ)))
    have hmin : Tendsto (fun k ↦ min (avg κ (fun y ↦ Real.log ‖f k y‖) x / K - u x) 0)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
        (Eventually.of_forall fun k ↦ min_le_right _ _)
      filter_upwards [eventually_ne_zero h hx] with k hk
      have hsub := log_norm_mul_integral_le (hf k) hk hκ.isCircledKernel
      refine min_le_min_right _ (sub_le_sub_right ?_ _)
      rw [le_div_iff₀ hK]
      exact hsub
    simpa using hmin.mul_const (g x)

private lemma abs_integral_mul_avg_sub_le {u g κ : Cn n → ℝ} {δ η R : ℝ}
    (hκ : IsCutoff (δ / 2) δ κ) (hδ0 : 0 < δ) (hδ : δ ≤ 1) (hu : LocallyIntegrable u)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hR : tsupport g ⊆ ball 0 R)
    (h : ∀ a b : Cn n, dist a b < δ → |g a - g b| ≤ η) :
    |(∫ x, u x * (avg κ g x / ∫ ζ, κ ζ)) - ∫ x, u x * g x|
      ≤ η * ∫ x in ball (0 : Cn n) (R + 1), |u x| := by
  set K := ∫ ζ, κ ζ
  have hK : 0 < K := hκ.integral_pos (by positivity)
  have hcont : Continuous (avg κ g) :=
    (contDiff_avg hκ.isTest.to_univ hg.locallyIntegrable).continuous
  have hzero (x : Cn n) (hx : x ∉ ball (0 : Cn n) (R + 1)) : avg κ g x / K - g x = 0 := by
    have hx' : R + 1 ≤ ‖x‖ := by simpa using hx
    have hg0 (y : Cn n) (hy : R ≤ ‖y‖) : g y = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ (mem_ball_zero_iff.1 (hR hmem)).not_ge hy
    have : avg κ g x = 0 := by
      refine integral_eq_zero_of_ae (ae_of_all _ fun ζ ↦ ?_)
      rcases eq_or_ne (κ ζ) 0 with h0 | h0
      · simp [h0]
      have h1 := hκ.norm_lt_of_ne_zero h0
      have h2 := norm_le_add_norm_add x ζ
      simp [hg0 (x + ζ) (by linarith)]
    rw [this, hg0 x (by linarith), zero_div, sub_zero]
  have hbd (x : Cn n) : |avg κ g x / K - g x| ≤ η := by
    rw [div_sub' hK.ne', abs_div, abs_of_pos hK, div_le_iff₀ hK, mul_comm K]
    exact abs_avg_sub_le_of_dist hκ hg h x
  have hBc : HasCompactSupport fun x ↦ avg κ g x / K - g x :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Cn n) (R + 1)) fun x hx ↦
      hzero x fun h ↦ hx (ball_subset_closedBall h)
  have hi1 : Integrable fun x ↦ u x * (avg κ g x / K - g x) :=
    hu.integrable_smul_right_of_hasCompactSupport ((hcont.div_const K).sub hg) hBc
  have hi2 : Integrable fun x ↦ u x * g x := hu.integrable_smul_right_of_hasCompactSupport hg hgc
  have hrw : (∫ x, u x * (avg κ g x / K)) - ∫ x, u x * g x
      = ∫ x, u x * (avg κ g x / K - g x) := by
    have : (fun x ↦ u x * (avg κ g x / K))
        = fun x ↦ u x * (avg κ g x / K - g x) + u x * g x := by
      funext x; ring
    rw [this, integral_add hi1 hi2, add_sub_cancel_right]
  have hui : IntegrableOn (fun x ↦ |u x|) (ball 0 (R + 1)) :=
    ((hu.integrableOn_isCompact (isCompact_closedBall 0 (R + 1))).mono_set
      ball_subset_closedBall).abs
  rw [hrw, ← integral_const_mul, ← integral_indicator measurableSet_ball, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    (IntegrableOn.integrable_indicator (hui.const_mul η) measurableSet_ball)
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ ball (0 : Cn n) (R + 1)
  · rw [indicator_of_mem hx, norm_mul, mul_comm η]
    exact mul_le_mul_of_nonneg_left (hbd x) (norm_nonneg _)
  · rw [indicator_of_notMem hx, hzero x hx, mul_zero, norm_zero]

private lemma eventually_le_integral_mul (hf : ∀ k, Differentiable ℂ (f k))
    (hF : Differentiable ℂ F) (h0 : ∃ z, F z ≠ 0) (h : TendstoLocallyUniformly f F atTop)
    {g : Cn n → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) (hg0 : ∀ x, 0 ≤ g x)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, (∫ x, Real.log ‖F x‖ * g x) - η ≤ ∫ x, Real.log ‖f k x‖ * g x := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_ball 0
  obtain ⟨M, hM0, hM⟩ := eventually_integral_abs_le hf hF h0 h (R + 1)
  set η' := η / (2 * (M + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨δ₀, hδ₀, hunif⟩ := Metric.uniformContinuous_iff.1
    (hgc.uniformContinuous_of_continuous hg) η' hη'0
  set δ := min δ₀ 1
  have hδ0 : 0 < δ := lt_min hδ₀ one_pos
  have hdist (a b : Cn n) (hab : dist a b < δ) : |g a - g b| ≤ η' :=
    (hunif (hab.trans_le (min_le_left _ _))).le
  obtain ⟨κ, hκ⟩ := exists_isCutoff n (r₁ := δ / 2) (r₂ := δ) (by positivity) (by linarith)
  set K := ∫ ζ, κ ζ
  have hmin := tendsto_integral_min_avg hf hF h0 h hg hgc hg0 hR hδ0 (min_le_right _ _) hκ hM
  filter_upwards [hM, hmin.eventually (eventually_ge_nhds (b := -(η / 2)) (by linarith))]
    with k hk hkmin
  set v : Cn n → ℝ := fun x ↦ Real.log ‖f k x‖
  set u : Cn n → ℝ := fun x ↦ Real.log ‖F x‖
  have hui : LocallyIntegrable u := locallyIntegrable_log_norm hF h0
  have hug : Integrable fun x ↦ u x * g x := hui.integrable_smul_right_of_hasCompactSupport hg hgc
  have hcont : Continuous (avg κ v) := (contDiff_avg hκ.isTest.to_univ hk.1).continuous
  have hag : Integrable fun x ↦ avg κ v x / K * g x :=
    ((hcont.div_const K).mul hg).integrable_of_hasCompactSupport hgc.mul_left
  have hmg : Integrable fun x ↦ min (avg κ v x / K - u x) 0 * g x := by
    refine ((hag.sub hug).inf (integrable_zero _ _ volume)).congr (ae_of_all _ fun x ↦ ?_)
    change min (avg κ v x / K * g x - u x * g x) 0 = min (avg κ v x / K - u x) 0 * g x
    rw [min_mul_of_nonneg _ _ (hg0 x), zero_mul, sub_mul]
  have hge : ∫ x, (u x * g x + min (avg κ v x / K - u x) 0 * g x)
      ≤ ∫ x, avg κ v x / K * g x := by
    refine integral_mono (hug.add hmg) hag fun x ↦ ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_left (avg κ v x / K - u x) 0]) (hg0 x)
  rw [integral_add hug hmg] at hge
  have heven (ζ : Cn n) : κ (-ζ) = κ ζ := by
    simpa using hκ.circled (-1) (by simp) ζ
  have hswap : ∫ x, avg κ v x / K * g x = ∫ x, v x * (avg κ g x / K) := by
    simp only [div_mul_eq_mul_div, mul_div_assoc', integral_div]
    rw [integral_avg_mul hκ.isCircledKernel.continuous hκ.isCircledKernel.hasCompactSupport heven
      hk.1 hg hgc]
  have herr := abs_integral_mul_avg_sub_le hκ hδ0 (min_le_right _ _) hk.1 hg hgc hR hdist
  have hsmall : η' * ∫ x in ball (0 : Cn n) (R + 1), |v x| ≤ η / 2 := by
    refine (mul_le_mul_of_nonneg_left hk.2 hη'0.le).trans ?_
    rw [hη', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have := (abs_le.1 (herr.trans hsmall)).2
  linarith

/-- If entire functions converge locally uniformly to `F ≢ 0`, then `log |f_k| → log |F|`
weakly. -/
theorem tendsto_integral_log_norm_mul (hf : ∀ k, Differentiable ℂ (f k))
    (hF : Differentiable ℂ F) (h0 : ∃ z, F z ≠ 0) (h : TendstoLocallyUniformly f F atTop)
    {g : Cn n → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun k ↦ ∫ x, Real.log ‖f k x‖ * g x) atTop (𝓝 (∫ x, Real.log ‖F x‖ * g x)) := by
  have key (g : Cn n → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) (hg0 : ∀ x, 0 ≤ g x) :
      Tendsto (fun k ↦ ∫ x, Real.log ‖f k x‖ * g x) atTop (𝓝 (∫ x, Real.log ‖F x‖ * g x)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [eventually_integral_mul_le hf hF h0 h hg hgc hg0 (half_pos hη),
      eventually_le_integral_mul hf hF h0 h hg hgc hg0 (half_pos hη)] with k h₁ h₂
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  set gp : Cn n → ℝ := fun x ↦ max (g x) 0 with hgp
  set gm : Cn n → ℝ := fun x ↦ max (-g x) 0 with hgm
  have hgpc : Continuous gp := hg.max continuous_const
  have hgmc : Continuous gm := hg.neg.max continuous_const
  have hsp : HasCompactSupport gp := hgc.comp_left (g := fun t ↦ max t 0) (max_self 0)
  have hsm : HasCompactSupport gm := hgc.comp_left (g := fun t ↦ max (-t) 0) (by simp)
  have hsplit (u : Cn n → ℝ) (hu : LocallyIntegrable u) :
      ∫ x, u x * g x = (∫ x, u x * gp x) - ∫ x, u x * gm x := by
    have hp : Integrable fun x ↦ u x * gp x :=
      hu.integrable_smul_right_of_hasCompactSupport hgpc hsp
    have hm : Integrable fun x ↦ u x * gm x :=
      hu.integrable_smul_right_of_hasCompactSupport hgmc hsm
    rw [← integral_sub hp hm]
    congr 1 with x
    rw [← mul_sub, hgp, hgm]
    simp only [max_zero_sub_max_neg_zero_eq_self]
  rw [hsplit _ (locallyIntegrable_log_norm hF h0)]
  obtain ⟨z, hz⟩ := h0
  refine ((key gp hgpc hsp fun x ↦ le_max_right _ _).sub
    (key gm hgmc hsm fun x ↦ le_max_right _ _)).congr' ?_
  filter_upwards [eventually_ne_zero h hz] with k hk
  exact (hsplit _ (locallyIntegrable_log_norm (hf k) ⟨z, hk⟩)).symm

end FH
