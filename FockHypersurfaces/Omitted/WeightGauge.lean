/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Gauge
public import FockHypersurfaces.Norms
public import FockHypersurfaces.Kernel

/-!
# The gauge of a weight on all balls, with a modulus of continuity

See `blueprint/M21_Omitted.md`, A0, A1 and C1.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace FH

variable {n : ℕ}

/-- The real part of an entire function is orthogonal to the forms `levi χ v`. -/
theorem integral_re_mul_levi {H : Cn n → ℂ} (hH : Differentiable ℂ H) {χ : Cn n → ℝ}
    (hχ : IsTest univ χ) (v : Cn n) : ∫ x, (H x).re * levi χ x v = 0 := by
  have hre : ContDiff ℝ 2 fun x ↦ (H x).re := reCLM.contDiff.comp
    ((hH.contDiff_of_finiteDimensional (n := 2)).restrict_scalars ℝ)
  rw [integral_mul_levi isOpen_univ hre.contDiffOn hχ v]
  have h0 (x : Cn n) : levi (fun x ↦ (H x).re) x v = 0 :=
    levi_re_eq_zero
      (hH.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ x (mem_univ _)) v
  simp [h0]

/-- A weight minus the real part of an entire function is a weight with the same bounds. -/
private theorem IsWeight.sub_re {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {H : Cn n → ℂ}
    (hH : Differentiable ℂ H) : IsWeight m M (fun z ↦ φ z - (H z).re) := by
  have hc : Continuous fun z ↦ (H z).re := continuous_re.comp hH.continuous
  have h (χ : Cn n → ℝ) (hχ : IsTest univ χ) (v : Cn n) :
      ∫ z, (φ z - (H z).re) * levi χ z v = ∫ z, φ z * levi χ z v := by
    simp_rw [sub_mul]
    rw [integral_sub (integrable_mul_levi hφ.continuous.locallyIntegrable hχ v)
      (integrable_mul_levi hc.locallyIntegrable hχ v), integral_re_mul_levi hH hχ, sub_zero]
  exact ⟨hφ.continuous.sub hc, hφ.pos, fun χ hχ h0 v ↦ (h χ hχ v).symm ▸ hφ.le_integral χ hχ h0 v,
    fun χ hχ h0 v ↦ (h χ hχ v).symm ▸ hφ.integral_le χ hχ h0 v⟩

private lemma IsWeight.max_upper {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) :
    IsWeight m (max M 0) φ :=
  ⟨hφ.continuous, hφ.pos, hφ.le_integral, fun χ hχ h0 v ↦
    (hφ.integral_le χ hχ h0 v).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (integral_nonneg h0)⟩

/-- A weight is uniformly close to a smooth function with the same Levi bounds. -/
theorem IsWeight.exists_smooth_uniformly_near {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) :
    ∃ ψ : Cn n → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x v, levi ψ x v ∈ Icc (m * ‖v‖ ^ 2) (M * ‖v‖ ^ 2)) ∧
      ∀ x, |ψ x - φ x| ≤ max M 0 := by
  obtain ⟨k, hk⟩ := exists_isCutoff n (r₁ := 1 / 2) (r₂ := 1) (by norm_num) (by norm_num)
  have hK : 0 < ∫ ζ, k ζ := hk.integral_pos (by norm_num)
  have hk' : IsTest univ k := hk.isTest.to_univ
  refine ⟨fun x ↦ (∫ ζ, k ζ)⁻¹ * avg k φ x,
    contDiff_const.mul (contDiff_avg hk' hφ.continuous.locallyIntegrable),
    hφ.levi_inv_mul_avg_mem hk' (fun ζ ↦ (hk.mem_Icc ζ).1) hK, fun x ↦ ?_⟩
  refine abs_inv_mul_sub_le hK ?_
  simpa using hφ.max_upper.abs_avg_sub_le (le_max_right _ _) hk x

/-- The difference of two averages of a bounded function, by the Lipschitz constant of the
kernel. -/
private lemma abs_avg_sub_avg_le {r R K : ℝ} {L : ℝ≥0} (hr1 : r ≤ 1)
    {k q : Cn n → ℝ} (hk : IsTest (ball 0 r) k) (hL : LipschitzWith L k) (hq : Continuous q)
    {z₀ z w : Cn n} (hb : ∀ x ∈ ball z₀ (R + 1), |q x| ≤ K) (hz : z ∈ ball z₀ R)
    (hw : w ∈ ball z₀ R) :
    |avg k q z - avg k q w| ≤ L * dist z w * K * volume.real (ball (0 : Cn n) (R + 1)) := by
  have hkc : Continuous k := hk.contDiff.continuous
  have hshift (a : Cn n) : avg k q a = ∫ y, k (y - a) * q y := by
    rw [avg, ← integral_sub_right_eq_self (fun ζ ↦ k ζ * q (a + ζ)) a]
    simp
  have hint (a : Cn n) : Integrable fun y ↦ k (y - a) * q y :=
    ((hkc.comp (continuous_id.sub continuous_const)).mul hq).integrable_of_hasCompactSupport
      (hk.comp_sub_univ a).hasCompactSupport.mul_right
  have hzero (a : Cn n) (ha : a ∈ ball z₀ R) (y : Cn n) (hy : y ∉ ball z₀ (R + 1)) :
      k (y - a) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h ↦ hy ?_
    have h1 := mem_ball_zero_iff.1 (hk.tsupport_subset h)
    rw [← dist_eq_norm] at h1
    rw [mem_ball] at ha ⊢
    linarith [dist_triangle y a z₀]
  rw [hshift, hshift, ← integral_sub (hint z) (hint w),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball z₀ (R + 1)) fun y hy ↦ by
      rw [hzero z hz y hy, hzero w hw y hy, zero_mul, sub_zero],
    ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := L * dist z w * K) measure_ball_lt_top
    fun y hy ↦ ?_).trans_eq ?_
  · rw [← sub_mul, norm_mul]
    refine mul_le_mul ?_ (hb y hy) (norm_nonneg _) (by positivity)
    rw [← dist_eq_norm]
    exact (hL.dist_le_mul _ _).trans_eq (by rw [dist_sub_left])
  · rw [measureReal_def, measureReal_def, Measure.addHaar_ball_center]

/-- Weights that are bounded on a ball are equicontinuous on the smaller ball. -/
private lemma exists_equicontinuity_modulus (n : ℕ) (m M K R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ d > 0, ∀ q : Cn n → ℝ, IsWeight m M q → ∀ z₀, (∀ x ∈ ball z₀ (R + 1), |q x| ≤ K) →
      ∀ z ∈ ball z₀ R, ∀ w ∈ ball z₀ R, dist z w < d → |q z - q w| ≤ η := by
  set M' := max M 0
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set r := min 1 √(η / (3 * (M' + 1)))
  have hr0 : 0 < r := lt_min one_pos (Real.sqrt_pos.2 (by positivity))
  have hMr : M' * r ^ 2 ≤ η / 3 := by
    have h1 : r ^ 2 ≤ η / (3 * (M' + 1)) :=
      (pow_le_pow_left₀ hr0.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) h1 (sq_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp
  obtain ⟨k, hk⟩ := exists_isCutoff n (half_pos hr0) (half_lt_self hr0)
  have hI : 0 < ∫ ζ, k ζ := hk.integral_pos (half_pos hr0)
  obtain ⟨L, hL⟩ := hk.isTest.contDiff.lipschitzWith_of_hasCompactSupport
    hk.isTest.hasCompactSupport (by simp)
  set A := (∫ ζ, k ζ)⁻¹ * (L * max K 0 * volume.real (ball (0 : Cn n) (R + 1))) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨η / (3 * (A + 1)), by positivity, fun q hq z₀ hb z hz w hw hzw ↦ ?_⟩
  have hnear (x : Cn n) : |(∫ ζ, k ζ)⁻¹ * avg k q x - q x| ≤ η / 3 :=
    (abs_inv_mul_sub_le hI (hq.max_upper.abs_avg_sub_le hM'0 hk x)).trans hMr
  have hmid : |(∫ ζ, k ζ)⁻¹ * avg k q z - (∫ ζ, k ζ)⁻¹ * avg k q w| ≤ η / 3 := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hI)]
    refine (mul_le_mul_of_nonneg_left (abs_avg_sub_avg_le (K := max K 0) (min_le_left _ _)
      hk.isTest hL hq.continuous (fun x hx ↦ (hb x hx).trans (le_max_left _ _)) hz hw)
      (inv_nonneg.2 hI.le)).trans ?_
    have h1 : (∫ ζ, k ζ)⁻¹ * (L * dist z w * max K 0 * volume.real (ball (0 : Cn n) (R + 1))) =
        A * dist z w := by rw [hA]; ring
    rw [h1]
    refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) hzw.le dist_nonneg
      (by positivity)).trans_eq ?_
    field_simp
  have h1 := abs_sub_le (q z) ((∫ ζ, k ζ)⁻¹ * avg k q z) (q w)
  have h2 := abs_sub_le ((∫ ζ, k ζ)⁻¹ * avg k q z) ((∫ ζ, k ζ)⁻¹ * avg k q w) (q w)
  rw [abs_sub_comm (q z) ((∫ ζ, k ζ)⁻¹ * avg k q z)] at h1
  linarith [hnear z, hnear w]

private lemma abs_exp_sub_one_le_exp_abs (x : ℝ) : |Real.exp x - 1| ≤ Real.exp |x| - 1 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.one_le_exp h])]
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h])]
    have h1 := Real.add_one_le_exp x
    have h2 := Real.add_one_le_exp (-x)
    linarith

/-- The Schwarz lemma on the complex line through `z` and `w`. -/
private lemma norm_sub_le_of_bounded {f : Cn n → ℂ} (hf : Differentiable ℂ f) {z w : Cn n}
    {B : ℝ} (hb : ∀ x ∈ ball z 2, ‖f x‖ ≤ B) (hw : w ∈ ball z 1) :
    ‖f w - f z‖ ≤ 3 * B * dist z w := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb z (mem_ball_self two_pos))
  rcases eq_or_ne w z with rfl | hne
  · simp
  set s := ‖w - z‖ with hs
  have hs0 : 0 < s := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hs1 : s < 1 := by rwa [mem_ball, dist_eq_norm] at hw
  set u : Cn n := (s : ℂ)⁻¹ • (w - z) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hs0.le, ← hs,
      inv_mul_cancel₀ hs0.ne']
  set g : ℂ → ℂ := fun t ↦ f (z + t • u)
  have hg : Differentiable ℂ g := hf.comp ((differentiable_id.smul_const u).const_add z)
  have h0 : g 0 = f z := by simp [g]
  have h1 : g s = f w := by simp [g, hu, smul_smul, hs0.ne']
  have hmaps : MapsTo g (ball 0 1) (closedBall (g 0) (2 * B)) := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm, h0, two_mul]
    refine (norm_sub_le _ _).trans (add_le_add (hb _ ?_) (hb z (mem_ball_self two_pos)))
    rw [mem_ball_zero_iff] at ht
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu1, mul_one]
    linarith
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg.differentiableOn hmaps
    (z := (s : ℂ)) (by rwa [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hs0.le])
  rw [h0, h1, dist_zero_right, norm_real, Real.norm_of_nonneg hs0.le, div_one, dist_eq_norm] at h
  rw [dist_eq_norm, norm_sub_rev z, ← hs]
  nlinarith

/-- The estimate of a difference of two products `a e^{-x}`. -/
private lemma abs_mul_exp_sub_le {a b x y N η L E : ℝ} (hη : 0 < η) (ha : 0 ≤ a)
    (haN : a * Real.exp (-x) ≤ N) (hab : |b - a| ≤ L) (hy : Real.exp (-y) ≤ E)
    (hLE : L * E ≤ η / 2 * N) (hxy : |y - x| ≤ Real.log (1 + η / 2)) :
    |b * Real.exp (-y) - a * Real.exp (-x)| ≤ η * N := by
  have hN : 0 ≤ N := (mul_nonneg ha (Real.exp_pos _).le).trans haN
  have h1 : |(b - a) * Real.exp (-y)| ≤ η / 2 * N := by
    rw [abs_mul, Real.abs_exp]
    exact (mul_le_mul hab hy (Real.exp_pos _).le ((abs_nonneg _).trans hab)).trans hLE
  have h2 : |a * (Real.exp (-y) - Real.exp (-x))| ≤ N * (η / 2) := by
    have h3 : Real.exp (-y) - Real.exp (-x) = Real.exp (-x) * (Real.exp (x - y) - 1) := by
      rw [mul_sub, ← Real.exp_add, mul_one]; ring_nf
    rw [h3, abs_mul, abs_mul, Real.abs_exp, abs_of_nonneg ha, ← mul_assoc]
    refine mul_le_mul haN ?_ (abs_nonneg _) hN
    rw [abs_sub_comm] at hxy
    refine (abs_exp_sub_one_le_exp_abs _).trans ?_
    have h4 := Real.exp_le_exp.2 hxy
    rw [Real.exp_log (by linarith)] at h4
    linarith
  have h5 : b * Real.exp (-y) - a * Real.exp (-x) =
      (b - a) * Real.exp (-y) + a * (Real.exp (-y) - Real.exp (-x)) := by ring
  rw [h5]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- For a weight `φ` and a point `z₀` there is one entire function `H` such that `φ - Re H` is
bounded and equicontinuous on every ball `B(z₀, R)`, with a bound and a modulus of continuity that
depend only on `n`, `m`, `M`, `R`. -/
theorem exists_weight_gauge (n : ℕ) (m M : ℝ) :
    ∃ (C : ℝ → ℝ) (d : ℝ → ℝ → ℝ), (∀ R η, 0 < η → 0 < d R η) ∧
      ∀ φ : Cn n → ℝ, IsWeight m M φ → ∀ z₀, ∃ H : Cn n → ℂ, Differentiable ℂ H ∧
        (∀ R, ∀ z ∈ ball z₀ R, |φ z - (H z).re| ≤ C R) ∧
        ∀ R η, 0 < η → ∀ z ∈ ball z₀ R, ∀ w ∈ ball z₀ R, dist z w < d R η →
          |(φ z - (H z).re) - (φ w - (H w).re)| ≤ η := by
  obtain ⟨C, hC⟩ := exists_gauge_ball n (max M 0)
  set C' : ℝ → ℝ := fun R ↦ max M 0 + C R
  have hd (R η : ℝ) : ∃ d : ℝ, 0 < η → 0 < d ∧ ∀ q : Cn n → ℝ, IsWeight m M q → ∀ z₀,
      (∀ x ∈ ball z₀ (R + 1), |q x| ≤ C' (R + 1)) →
      ∀ z ∈ ball z₀ R, ∀ w ∈ ball z₀ R, dist z w < d → |q z - q w| ≤ η := by
    by_cases hη : 0 < η
    · obtain ⟨d, hd0, hd⟩ := exists_equicontinuity_modulus n m M (C' (R + 1)) R hη
      exact ⟨d, fun _ ↦ ⟨hd0, hd⟩⟩
    · exact ⟨0, fun h ↦ absurd h hη⟩
  choose d hd using hd
  refine ⟨C', d, fun R η hη ↦ (hd R η hη).1, fun φ hφ z₀ ↦ ?_⟩
  obtain ⟨ψ, hψ, hlevi, hnear⟩ := hφ.exists_smooth_uniformly_near
  have habs (z v : Cn n) : |levi ψ z v| ≤ max M 0 * ‖v‖ ^ 2 := by
    have h0 : 0 ≤ levi ψ z v := (mul_nonneg hφ.pos.le (sq_nonneg _)).trans (hlevi z v).1
    rw [abs_of_nonneg h0]
    exact (hlevi z v).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  obtain ⟨H, hH, hb⟩ := hC ψ hψ habs z₀
  have hbound (R : ℝ) (z : Cn n) (hz : z ∈ ball z₀ R) : |φ z - (H z).re| ≤ C' R := by
    have h := abs_sub_le (φ z) (ψ z) (H z).re
    rw [abs_sub_comm (φ z) (ψ z)] at h
    exact h.trans (add_le_add (hnear z) (hb R z hz))
  exact ⟨H, hH, hbound, fun R η hη ↦ (hd R η hη).2 _ (hφ.sub_re hH) z₀ (hbound (R + 1))⟩

/-- The functions `|F| e^{-φ}`, `F ∈ BF^∞_φ` of norm `1`, have a common modulus of continuity, which
depends only on `n`, `m`, `M`. -/
theorem exists_modulus (n : ℕ) (m M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ φ : Cn n → ℝ, IsWeight m M φ → ∀ F : Cn n → ℂ, MemFock φ ∞ F →
      ∀ z w, dist z w < δ →
        |‖F z‖ * Real.exp (-φ z) - ‖F w‖ * Real.exp (-φ w)| ≤ η * (fockNorm φ ∞ F).toReal := by
  obtain ⟨C, d, hd0, h⟩ := exists_weight_gauge n m M
  set η' := Real.log (1 + η / 2)
  have hη'0 : 0 < η' := Real.log_pos (by linarith)
  set E := Real.exp (C 2)
  have hE : 0 < E := Real.exp_pos _
  refine ⟨min (min (d 2 η') 1) (η / (6 * E * E)),
    lt_min (lt_min (hd0 2 η' hη'0) one_pos) (by positivity), fun φ hφ F hF z w hzw ↦ ?_⟩
  simp only [lt_min_iff] at hzw
  obtain ⟨⟨hzwd, hzw1⟩, hzwη⟩ := hzw
  obtain ⟨H, hH, hbd, hmod⟩ := h φ hφ z
  set N := (fockNorm φ ∞ F).toReal
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hN (x : Cn n) : ‖F x‖ * Real.exp (-φ x) ≤ N :=
    (ENNReal.ofReal_le_iff_le_toReal hF.2.ne).1 (ofReal_le_fockNorm_top φ F x)
  set f : Cn n → ℂ := fun x ↦ F x * cexp (-H x) with hf
  set q : Cn n → ℝ := fun x ↦ φ x - (H x).re with hq
  have hfq (x : Cn n) : ‖F x‖ * Real.exp (-φ x) = ‖f x‖ * Real.exp (-q x) := by
    rw [hf, hq, norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add, neg_re]
    ring_nf
  have hfb (x : Cn n) (hx : x ∈ ball z 2) : ‖f x‖ ≤ N * E := by
    have h1 : ‖f x‖ = ‖F x‖ * Real.exp (-φ x) * Real.exp (q x) := by
      rw [hfq, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [h1]
    exact mul_le_mul (hN x) (Real.exp_le_exp.2 ((le_abs_self _).trans (hbd 2 x hx)))
      (Real.exp_pos _).le hN0
  have hfd : Differentiable ℂ f := hF.1.mul hH.neg.cexp
  have hwz : w ∈ ball z 1 := by rwa [mem_ball']
  have hlip := norm_sub_le_of_bounded hfd hfb hwz
  have hqzw : |q w - q z| ≤ η' := by
    rw [abs_sub_comm]
    exact hmod 2 η' hη'0 z (mem_ball_self two_pos) w (ball_subset_ball one_le_two hwz) hzwd
  have hqw : Real.exp (-q w) ≤ E := Real.exp_le_exp.2
    ((neg_le_abs _).trans (hbd 2 w (ball_subset_ball one_le_two hwz)))
  have h1 : (3 * (N * E) * dist z w) * E ≤ η / 2 * N := by
    refine (le_of_eq (by ring : _ = 3 * N * E * E * dist z w)).trans ?_
    refine (mul_le_mul_of_nonneg_left hzwη.le (by positivity)).trans_eq ?_
    field_simp
    ring
  rw [abs_sub_comm, hfq, hfq]
  exact abs_mul_exp_sub_le hη (norm_nonneg _) (hfq z ▸ hN z)
    ((abs_norm_sub_norm_le _ _).trans hlip) hqw h1 hqzw

end FH
