/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Sequences.Slices

/-!
# The weight of the example of NOTEBOOK N-35

The weight is `|z|² + |w|²` plus a small multiple of the sum of the bumps
`R_k² P((z - a_k) / R_k, w / R_k)`, `P(z, w) = 2 χ(|z|²) Re (z² e^{i Re w})`, with `R_k = 2^k R` and
`a_k = 8 R_k`. See `blueprint/M21_Omitted.md`, part E.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

/-- The radius `R_k = 2^k R` of the `k`-th bump of the example. -/
def exampleRadius (R : ℝ) (k : ℕ) : ℝ := 2 ^ k * R

/-- The centre `a_k = 8 R_k` of the `k`-th bump of the example, in the first variable. -/
def exampleCentre (R : ℝ) (k : ℕ) : ℂ := (8 * exampleRadius R k : ℝ)

/-! ### The bump -/

/-- The cut-off: `1` on `(-∞, 9/4]` and `0` on `[4, ∞)`. -/
private def exampleCutoff (t : ℝ) : ℝ := Real.smoothTransition ((4 - t) * (4 / 7))

/-- The model `2 Re (z² e^{i Re w})` of the bump. -/
private def exampleModel (y : Cn 2) : ℝ := 2 * (y 0 ^ 2 * cexp (I * (y 1).re)).re

/-- The bump `P(z, w) = 2 χ(|z|²) Re (z² e^{i Re w})`. -/
private def exampleBump (y : Cn 2) : ℝ := exampleCutoff (‖y 0‖ ^ 2) * exampleModel y

private theorem contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ fun y : Cn 2 ↦ y i :=
  ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff

private theorem contDiff_exampleModel : ContDiff ℝ ∞ exampleModel := by
  have h1 : ContDiff ℝ ∞ fun y : Cn 2 ↦ ((y 1).re : ℂ) :=
    ofRealCLM.contDiff.comp (reCLM.contDiff.comp (contDiff_coord 1))
  have h2 : ContDiff ℝ ∞ fun y : Cn 2 ↦ y 0 ^ 2 * cexp (I * (y 1).re) :=
    ((contDiff_coord 0).pow 2).mul (contDiff_const.mul h1).cexp
  exact contDiff_const.mul (reCLM.contDiff.comp h2)

private theorem contDiff_exampleBump : ContDiff ℝ ∞ exampleBump := by
  have h1 : ContDiff ℝ ∞ fun y : Cn 2 ↦ ‖y 0‖ ^ 2 := (contDiff_coord 0).norm_sq ℂ
  exact (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub h1).mul contDiff_const)).mul contDiff_exampleModel

private theorem norm_lt_of_exampleBump_ne_zero {y : Cn 2} (h : exampleBump y ≠ 0) :
    ‖y 0‖ < 2 := by
  by_contra h2
  push Not at h2
  refine h (mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos ?_) _)
  nlinarith

private theorem exampleBump_eventuallyEq {y : Cn 2} (h : ‖y 0‖ < 3 / 2) :
    exampleBump =ᶠ[𝓝 y] exampleModel := by
  have hc : Continuous fun x : Cn 2 ↦ ‖x 0‖ := (contDiff_coord 0).continuous.norm
  filter_upwards [hc.continuousAt.eventually_lt_const h] with x hx
  have h0 := norm_nonneg (x 0)
  rw [exampleBump, exampleCutoff, Real.smoothTransition.one_of_one_le (by nlinarith), one_mul]

/-! ### The Levi form of the bump -/

private theorem levi_congr {u w : Cn 2 → ℝ} {x : Cn 2} (h : u =ᶠ[𝓝 x] w) (v : Cn 2) :
    levi u x v = levi w x v := by
  have h2 : fderiv ℝ (fderiv ℝ u) x = fderiv ℝ (fderiv ℝ w) x :=
    Filter.EventuallyEq.fderiv_eq h.fderiv
  rw [levi, levi, h2]

private theorem fderiv_fderiv_eq_deriv_line {u : Cn 2 → ℝ} (hu : ContDiff ℝ 2 u) (y w : Cn 2) :
    fderiv ℝ (fderiv ℝ u) y w w = deriv (deriv fun t : ℝ ↦ u (y + t • w)) 0 := by
  have hl (t : ℝ) : HasDerivAt (fun t : ℝ ↦ y + t • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add y
  have h1 : deriv (fun t : ℝ ↦ u (y + t • w)) = fun t ↦ fderiv ℝ u (y + t • w) w := by
    funext t
    exact ((hu.differentiable two_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have h2 : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have h3 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (y + t • w))
      (fderiv ℝ (fderiv ℝ u) y w) 0 := by
    have h4 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) y) (y + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]
      exact (h2 y).hasFDerivAt
    exact h4.comp_hasDerivAt (0 : ℝ) (hl 0)
  have h5 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (y + t • w) w)
      (fderiv ℝ (fderiv ℝ u) y w w) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  rw [h1, h5.deriv]

private theorem deriv_deriv_model (z a E : ℂ) (b : ℝ) :
    deriv (deriv fun t : ℝ ↦ 2 * ((z + t * a) ^ 2 * (E * cexp (I * (t * b)))).re) 0 =
      2 * ((2 * a ^ 2 + 4 * I * a * b * z - b ^ 2 * z ^ 2) * E).re := by
  have hl (t : ℝ) : HasDerivAt (fun t : ℝ ↦ z + t * a) a t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const a).const_add z
  have he (t : ℝ) : HasDerivAt (fun t : ℝ ↦ E * cexp (I * (t * b)))
      (E * cexp (I * (t * b)) * (I * b)) t := by
    have h := (((hasDerivAt_id t).ofReal_comp.mul_const (b : ℂ)).const_mul I).cexp.const_mul E
    simpa [mul_assoc] using h
  have h1 : (deriv fun t : ℝ ↦ 2 * ((z + t * a) ^ 2 * (E * cexp (I * (t * b)))).re) =
      fun t : ℝ ↦ 2 * ((2 * a * (z + t * a) + I * b * (z + t * a) ^ 2) *
        (E * cexp (I * (t * b)))).re := by
    funext t
    have h := (reCLM.hasFDerivAt.comp_hasDerivAt t (((hl t).pow 2).mul (he t))).const_mul 2
    refine h.deriv.trans ?_
    simp only [reCLM_apply, Pi.pow_apply]
    congr 2
    push_cast
    ring
  have h2 := (reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((((hl 0).const_mul (2 * a)).add (((hl 0).pow 2).const_mul (I * b)))).mul (he 0))).const_mul 2
  rw [h1]
  refine h2.deriv.trans ?_
  simp only [reCLM_apply, Pi.add_apply, Pi.pow_apply, ofReal_zero, zero_mul, add_zero, mul_zero,
    Complex.exp_zero, mul_one]
  congr 2
  push_cast
  linear_combination (b : ℂ) ^ 2 * z ^ 2 * E * I_sq

private theorem hess_model (y w : Cn 2) :
    fderiv ℝ (fderiv ℝ exampleModel) y w w =
      2 * Complex.re ((2 * w 0 ^ 2 + 4 * I * w 0 * (w 1).re * y 0 - (w 1).re ^ 2 * y 0 ^ 2) *
        cexp (I * (y 1).re)) := by
  rw [fderiv_fderiv_eq_deriv_line (contDiff_infty.1 contDiff_exampleModel 2), ← deriv_deriv_model]
  have h : (fun t : ℝ ↦ exampleModel (y + t • w)) = fun t : ℝ ↦
      2 * ((y 0 + t * w 0) ^ 2 * (cexp (I * (y 1).re) * cexp (I * (t * (w 1).re)))).re := by
    funext t
    rw [exampleModel, ← Complex.exp_add]
    simp [mul_add]
  rw [h]

/-- The Levi form of the bump where the cut-off is constant. -/
private theorem levi_exampleBump {y : Cn 2} (h : ‖y 0‖ < 3 / 2) (v : Cn 2) :
    levi exampleBump y v = 2 * (I * y 0 * cexp (I * (y 1).re) * v 0 * conj (v 1)).re -
      ‖v 1‖ ^ 2 / 2 * (y 0 ^ 2 * cexp (I * (y 1).re)).re := by
  rw [levi_congr (exampleBump_eventuallyEq h), levi, hess_model, hess_model]
  set E := cexp (I * (y 1).re)
  have e0 : (I • v) 0 = I * v 0 := rfl
  have e1 : (I • v) 1 = I * v 1 := rfl
  have hn : ‖v 1‖ ^ 2 = (v 1).re ^ 2 + (v 1).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [e0, e1, hn]
  generalize v 0 = a
  generalize v 1 = b
  generalize y 0 = z
  simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, I_re, I_im, ofReal_re, ofReal_im,
    conj_re, conj_im, pow_two, re_ofNat, im_ofNat]
  ring

/-! ### The global bound -/

private theorem exampleBump_add_single (y : Cn 2) (c : ℂ) (n : ℤ) (hc : c.re = n * (2 * Real.pi)) :
    exampleBump (y + EuclideanSpace.single 1 c) = exampleBump y := by
  have h0 : (y + EuclideanSpace.single 1 c : Cn 2) 0 = y 0 := by simp
  have h1 : (y + EuclideanSpace.single 1 c : Cn 2) 1 = y 1 + c := by simp
  have he : cexp (I * ((y 1 + c).re : ℂ)) = cexp (I * (y 1).re) := by
    have : I * ((y 1 + c).re : ℂ) = I * (y 1).re + n * (2 * Real.pi * I) := by
      rw [add_re, hc]
      push_cast
      ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [exampleBump, exampleBump, exampleModel, exampleModel, h0, h1, he]

private theorem hess_periodic (y : Cn 2) (c : ℂ) (n : ℤ) (hc : c.re = n * (2 * Real.pi)) :
    fderiv ℝ (fderiv ℝ exampleBump) (y + EuclideanSpace.single 1 c) =
      fderiv ℝ (fderiv ℝ exampleBump) y := by
  have h : (fun x ↦ exampleBump (x + EuclideanSpace.single 1 c)) = exampleBump :=
    funext fun x ↦ exampleBump_add_single x c n hc
  have h1 : fderiv ℝ exampleBump =
      fun x ↦ fderiv ℝ exampleBump (x + EuclideanSpace.single 1 c) := by
    funext x
    conv_lhs => rw [← h]
    exact fderiv_comp_add_right _
  conv_rhs => rw [h1]
  rw [fderiv_comp_add_right]

private theorem hess_eq_zero {y : Cn 2} (hy : 2 < ‖y 0‖) (w : Cn 2) :
    fderiv ℝ (fderiv ℝ exampleBump) y w w = 0 := by
  have h : exampleBump =ᶠ[𝓝 y] fun _ ↦ 0 := by
    have hc : Continuous fun x : Cn 2 ↦ ‖x 0‖ := (contDiff_coord 0).continuous.norm
    filter_upwards [hc.continuousAt.eventually_const_lt hy] with x hx
    by_contra h
    exact (norm_lt_of_exampleBump_ne_zero h).not_gt hx
  have h2 : fderiv ℝ (fderiv ℝ exampleBump) y =
      fderiv ℝ (fderiv ℝ fun _ : Cn 2 ↦ (0 : ℝ)) y := Filter.EventuallyEq.fderiv_eq h.fderiv
  rw [h2]
  simp

private theorem continuous_hess :
    Continuous fun p : Cn 2 × Cn 2 ↦ fderiv ℝ (fderiv ℝ exampleBump) p.1 p.2 p.2 := by
  have h : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ exampleBump)) :=
    ((contDiff_infty.1 contDiff_exampleBump 2).fderiv_right (m := 1) le_rfl).fderiv_right
      (m := 0) le_rfl
  exact (((h.comp contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd).continuous

/-- A compact set which contains a period of the bump. -/
private theorem exists_compact_period :
    ∃ K : Set (Cn 2), IsCompact K ∧ ∀ y : Cn 2, ‖y 0‖ ≤ 2 → ∃ (c : ℂ) (n : ℤ),
      c.re = n * (2 * Real.pi) ∧ y + EuclideanSpace.single 1 c ∈ K := by
  set e : ℂ × ℝ → Cn 2 := fun p ↦
    p.1 • EuclideanSpace.single 0 1 + (p.2 : ℂ) • EuclideanSpace.single 1 1 with he
  have hec : Continuous e := (continuous_fst.smul continuous_const).add
    ((continuous_ofReal.comp continuous_snd).smul continuous_const)
  refine ⟨e '' (closedBall 0 2 ×ˢ Icc 0 (2 * Real.pi)),
    ((isCompact_closedBall _ _).prod isCompact_Icc).image hec, fun y hy ↦ ?_⟩
  set n : ℤ := -⌊(y 1).re / (2 * Real.pi)⌋ with hn
  refine ⟨⟨n * (2 * Real.pi), -(y 1).im⟩, n, rfl,
    (y 0, (y 1).re + n * (2 * Real.pi)), ⟨by simpa using hy, ?_⟩, ?_⟩
  · have hπ : 0 < 2 * Real.pi := by positivity
    have h1 := (le_div_iff₀ hπ).1 (Int.floor_le ((y 1).re / (2 * Real.pi)))
    have h2 := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one ((y 1).re / (2 * Real.pi)))
    simp only [hn, Int.cast_neg, mem_Icc]
    constructor <;> linarith
  · ext i
    fin_cases i
    · simp [he]
    · refine Complex.ext ?_ ?_ <;> simp [he]

private theorem exists_abs_hess_le : ∃ C : ℝ, ∀ y w : Cn 2,
    |fderiv ℝ (fderiv ℝ exampleBump) y w w| ≤ C * ‖w‖ ^ 2 := by
  obtain ⟨K, hK, hper⟩ := exists_compact_period
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall (0 : Cn 2) 1)).exists_bound_of_continuousOn
    continuous_hess.continuousOn
  refine ⟨max C 0, fun y w ↦ ?_⟩
  have h0 : 0 ≤ max C 0 * ‖w‖ ^ 2 := mul_nonneg (le_max_right _ _) (sq_nonneg _)
  by_cases hy : 2 < ‖y 0‖
  · rwa [hess_eq_zero hy, abs_zero]
  obtain ⟨c, n, hc, hmem⟩ := hper y (not_lt.1 hy)
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  set u : Cn 2 := ‖w‖⁻¹ • w with hu
  have hwu : w = ‖w‖ • u := by
    rw [hu, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]
  have hu1 : u ∈ closedBall (0 : Cn 2) 1 := by
    rw [mem_closedBall_zero_iff, hu, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  have h1 := hC (y + EuclideanSpace.single 1 c, u) ⟨hmem, hu1⟩
  rw [Real.norm_eq_abs] at h1
  dsimp only at h1
  rw [hess_periodic y c n hc] at h1
  have h2 : fderiv ℝ (fderiv ℝ exampleBump) y w w =
      ‖w‖ ^ 2 * fderiv ℝ (fderiv ℝ exampleBump) y u u := by
    conv_lhs => rw [hwu]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [h2, abs_mul, abs_of_nonneg (sq_nonneg ‖w‖), mul_comm]
  exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (sq_nonneg _)

private theorem exists_abs_levi_exampleBump_le :
    ∃ C : ℝ, 0 < C ∧ ∀ y v : Cn 2, |levi exampleBump y v| ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_abs_hess_le
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun y v ↦ ?_⟩
  have h (w : Cn 2) : |fderiv ℝ (fderiv ℝ exampleBump) y w w| ≤ max C 1 * ‖w‖ ^ 2 :=
    (hC y w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have h1 := h v
  have h2 := h (I • v)
  rw [norm_smul, norm_I, one_mul] at h2
  have h3 : 0 ≤ max C 1 * ‖v‖ ^ 2 := mul_nonneg (zero_le_one.trans (le_max_right _ _))
    (sq_nonneg _)
  rw [levi, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num)]
  exact (abs_add_le _ _).trans (by linarith)

/-! ### The weight -/

/-- The point `(a_k, 0)`. -/
private def examplePole (R : ℝ) (k : ℕ) : Cn 2 := EuclideanSpace.single 0 (exampleCentre R k)

/-- The variable of the `k`-th bump. -/
private def exampleMap (R : ℝ) (k : ℕ) (x : Cn 2) : Cn 2 :=
  (((exampleRadius R k)⁻¹ : ℝ) : ℂ) • (x - examplePole R k)

/-- The `k`-th bump `R_k² P((z - a_k) / R_k, w / R_k)`. -/
private def exampleTerm (R : ℝ) (k : ℕ) (x : Cn 2) : ℝ :=
  exampleRadius R k ^ 2 * exampleBump (exampleMap R k x)

/-- The weight `|z|² + |w|² + δ ∑ R_k² P(…)`. -/
private def exampleWeight (δ R : ℝ) (x : Cn 2) : ℝ := ‖x‖ ^ 2 + δ * ∑' k, exampleTerm R k x

private theorem exampleRadius_pos {R : ℝ} (hR : 0 < R) (k : ℕ) : 0 < exampleRadius R k :=
  mul_pos (pow_pos two_pos k) hR

/-- The radii are at least `R`. -/
theorem le_exampleRadius {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : R ≤ exampleRadius R k :=
  le_mul_of_one_le_left hR (one_le_pow₀ one_le_two)

private theorem norm_exampleMap_zero {R : ℝ} (hR : 0 < R) (k : ℕ) (x : Cn 2) :
    ‖exampleMap R k x 0‖ = dist (x 0) (exampleCentre R k) / exampleRadius R k := by
  have h : exampleMap R k x 0 =
      (((exampleRadius R k)⁻¹ : ℝ) : ℂ) * (x 0 - exampleCentre R k) := by
    simp [exampleMap, examplePole]
  rw [h, norm_mul, Complex.norm_of_nonneg (inv_nonneg.2 (exampleRadius_pos hR k).le),
    dist_eq_norm, inv_mul_eq_div]

private theorem dist_le_of_exampleTerm_ne_zero {R : ℝ} (hR : 0 < R) {k : ℕ} {x : Cn 2}
    (h : exampleTerm R k x ≠ 0) : dist (x 0) (exampleCentre R k) < 2 * exampleRadius R k := by
  have h2 := norm_lt_of_exampleBump_ne_zero (right_ne_zero_of_mul h)
  rwa [norm_exampleMap_zero hR, div_lt_iff₀ (exampleRadius_pos hR k)] at h2

/-- The discs which contain the supports of two bumps are far from each other. -/
private theorem le_dist_of_discs {R : ℝ} (hR : 0 < R) {j k : ℕ} (hjk : j < k) {z w : ℂ}
    (hz : dist z (exampleCentre R j) < 2 * exampleRadius R j)
    (hw : dist w (exampleCentre R k) < 2 * exampleRadius R k) : 2 * R ≤ dist z w := by
  have h1 : 2 * exampleRadius R j ≤ exampleRadius R k := by
    rw [exampleRadius, exampleRadius, ← mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hjk) hR.le
  have h2 : dist (exampleCentre R j) (exampleCentre R k) =
      8 * exampleRadius R k - 8 * exampleRadius R j := by
    rw [exampleCentre, exampleCentre, Complex.isometry_ofReal.dist_eq, Real.dist_eq,
      abs_sub_comm, abs_of_nonneg (by linarith [exampleRadius_pos hR j])]
  have h3 := dist_triangle4 (exampleCentre R j) z w (exampleCentre R k)
  rw [dist_comm (exampleCentre R j) z] at h3
  have := le_exampleRadius hR.le j
  linarith

private theorem weight_eventuallyEq_of_near {R : ℝ} (hR : 0 < R) (δ : ℝ) {k : ℕ} {x : Cn 2}
    (h : ∀ y ∈ ball x (R / 2), ∀ j ≠ k, exampleTerm R j y = 0) :
    exampleWeight δ R =ᶠ[𝓝 x] fun y ↦ ‖y‖ ^ 2 + δ * exampleTerm R k y := by
  filter_upwards [ball_mem_nhds x (half_pos hR)] with y hy
  rw [exampleWeight, tsum_eq_single k (h y hy)]

private theorem terms_eq_zero {R : ℝ} (hR : 0 < R) {k : ℕ} {x x' : Cn 2}
    (hx : dist (x 0) (exampleCentre R k) < 2 * exampleRadius R k) (hxx : dist (x 0) (x' 0) < R)
    (j : ℕ) (hj : j ≠ k) : exampleTerm R j x' = 0 := by
  by_contra h
  have h2 := dist_le_of_exampleTerm_ne_zero hR h
  rcases lt_or_gt_of_ne hj with hlt | hlt
  · have := le_dist_of_discs hR hlt h2 hx
    rw [dist_comm] at this
    linarith
  · have := le_dist_of_discs hR hlt hx h2
    linarith

private theorem weight_eventuallyEq_of_disc {R : ℝ} (hR : 0 < R) (δ : ℝ) {k : ℕ} {x : Cn 2}
    (h : dist (x 0) (exampleCentre R k) < 3 / 2 * exampleRadius R k) :
    exampleWeight δ R =ᶠ[𝓝 x] fun y ↦ ‖y‖ ^ 2 + δ * exampleTerm R k y := by
  refine weight_eventuallyEq_of_near hR δ fun y hy j hj ↦ ?_
  have h1 := (PiLp.dist_apply_le y x 0).trans_lt (mem_ball.1 hy)
  rw [dist_comm] at h1
  have := le_exampleRadius hR.le k
  refine terms_eq_zero hR (x := x) (by linarith) (by linarith) j hj

private theorem exists_weight_eventuallyEq {R : ℝ} (hR : 0 < R) (δ : ℝ) (x : Cn 2) :
    ∃ k, exampleWeight δ R =ᶠ[𝓝 x] fun y ↦ ‖y‖ ^ 2 + δ * exampleTerm R k y := by
  by_cases h : ∃ k, ∃ y ∈ ball x (R / 2), exampleTerm R k y ≠ 0
  · obtain ⟨k, y, hy, hk⟩ := h
    refine ⟨k, weight_eventuallyEq_of_near hR δ fun y' hy' j hj ↦ ?_⟩
    refine terms_eq_zero hR (dist_le_of_exampleTerm_ne_zero hR hk) ?_ j hj
    have h1 := (PiLp.dist_apply_le y y' 0).trans (dist_triangle_right y y' x)
    have := mem_ball.1 hy
    have := mem_ball.1 hy'
    linarith
  · push Not at h
    exact ⟨0, weight_eventuallyEq_of_near hR δ fun y hy j _ ↦ h j y hy⟩

private theorem contDiff_exampleTerm (R : ℝ) (k : ℕ) : ContDiff ℝ ∞ (exampleTerm R k) := by
  have h : ContDiff ℝ ∞ (exampleMap R k) :=
    (contDiff_id.sub contDiff_const).const_smul (((exampleRadius R k)⁻¹ : ℝ) : ℂ)
  exact contDiff_const.mul (contDiff_exampleBump.comp h)

private theorem contDiff_exampleWeight {R : ℝ} (hR : 0 < R) (δ : ℝ) :
    ContDiff ℝ ∞ (exampleWeight δ R) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  obtain ⟨k, hk⟩ := exists_weight_eventuallyEq hR δ x
  refine ContDiffAt.congr_of_eventuallyEq ?_ hk
  exact ((contDiff_norm_sq ℂ).add (contDiff_const.mul (contDiff_exampleTerm R k))).contDiffAt

private theorem levi_exampleTerm {R : ℝ} (hR : 0 < R) (k : ℕ) (x v : Cn 2) :
    levi (exampleTerm R k) x v = levi exampleBump (exampleMap R k x) v := by
  set r : ℂ := (((exampleRadius R k)⁻¹ : ℝ) : ℂ) with hr
  have hd : HasFDerivAt (𝕜 := ℂ) (exampleMap R k) (r • ContinuousLinearMap.id ℂ (Cn 2)) x :=
    ((hasFDerivAt_id x).sub_const (examplePole R k)).const_smul r
  have han : AnalyticAt ℂ (exampleMap R k) x :=
    (analyticAt_id.sub analyticAt_const).const_smul (c := r)
  have hP : ContDiff ℝ 2 exampleBump := contDiff_infty.1 contDiff_exampleBump 2
  have h2 : ContDiffAt ℝ 2 (fun y ↦ exampleBump (exampleMap R k y)) x :=
    hP.contDiffAt.comp x (han.restrictScalars (𝕜 := ℝ)).contDiffAt
  unfold exampleTerm
  rw [levi_const_mul _ h2, levi_comp_analyticAt hP.contDiffAt han, hd.fderiv]
  change _ * levi exampleBump _ (r • v) = _
  rw [levi_smul hP.contDiffAt, hr, Complex.norm_of_nonneg
    (inv_nonneg.2 (exampleRadius_pos hR k).le), ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (exampleRadius_pos hR k).ne', one_pow, one_mul]

private theorem levi_exampleWeight_of_eq {R δ : ℝ} (hR : 0 < R) {k : ℕ} {x : Cn 2}
    (h : exampleWeight δ R =ᶠ[𝓝 x] fun y ↦ ‖y‖ ^ 2 + δ * exampleTerm R k y) (v : Cn 2) :
    levi (exampleWeight δ R) x v = ‖v‖ ^ 2 + δ * levi exampleBump (exampleMap R k x) v := by
  have h1 : ContDiffAt ℝ 2 (fun y : Cn 2 ↦ ‖y‖ ^ 2) x := (contDiff_norm_sq ℂ).contDiffAt
  have h2 : ContDiffAt ℝ 2 (exampleTerm R k) x :=
    (contDiff_infty.1 (contDiff_exampleTerm R k) 2).contDiffAt
  rw [levi_congr h, levi_add h1 (contDiffAt_const.mul h2), levi_const_mul _ h2,
    levi_exampleTerm hR]
  have h3 := levi_norm_sub_sq 0 x v
  simp only [sub_zero] at h3
  rw [h3]

private theorem levi_exampleWeight_mem {R δ C : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) (hδC : δ * C ≤ 1 / 2)
    (hC : ∀ y v : Cn 2, |levi exampleBump y v| ≤ C * ‖v‖ ^ 2) (x v : Cn 2) :
    levi (exampleWeight δ R) x v ∈ Icc (1 / 2 * ‖v‖ ^ 2) (3 / 2 * ‖v‖ ^ 2) := by
  obtain ⟨k, hk⟩ := exists_weight_eventuallyEq hR δ x
  rw [levi_exampleWeight_of_eq hR hk]
  have h1 : |δ * levi exampleBump (exampleMap R k x) v| ≤ 1 / 2 * ‖v‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg hδ]
    refine (mul_le_mul_of_nonneg_left (hC _ _) hδ).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδC (sq_nonneg _)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  constructor <;> linarith

/-! ### The test vectors -/

private theorem norm_sq_vec (t : ℂ) : ‖(!₂[1, t] : Cn 2)‖ ^ 2 = 1 + ‖t‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

private theorem exists_levi_le_one {R δ : ℝ} (hR : 0 < R) {k : ℕ} {x : Cn 2}
    (h : dist (x 0) (exampleCentre R k) < 3 / 2 * exampleRadius R k) :
    ∃ v : Cn 2, v 0 = 1 ∧ levi (exampleWeight δ R) x v ≤ 1 := by
  refine ⟨!₂[1, 0], by simp, ?_⟩
  have hy : ‖exampleMap R k x 0‖ < 3 / 2 := by
    rwa [norm_exampleMap_zero hR, div_lt_iff₀ (exampleRadius_pos hR k)]
  rw [levi_exampleWeight_of_eq hR (weight_eventuallyEq_of_disc hR δ h), levi_exampleBump hy,
    norm_sq_vec]
  simp

private theorem exists_levi_le_sub {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) {k : ℕ}
    {x : Cn 2} (h' : 1 / 2 * exampleRadius R k ≤ dist (x 0) (exampleCentre R k))
    (h : dist (x 0) (exampleCentre R k) < 3 / 2 * exampleRadius R k) :
    ∃ v : Cn 2, v 0 = 1 ∧ levi (exampleWeight δ R) x v ≤ 1 - δ ^ 2 / 8 := by
  set y := exampleMap R k x with hyd
  have hy : ‖y 0‖ < 3 / 2 := by
    rwa [hyd, norm_exampleMap_zero hR, div_lt_iff₀ (exampleRadius_pos hR k)]
  have hy' : 1 / 2 ≤ ‖y 0‖ := by
    rwa [hyd, norm_exampleMap_zero hR, le_div_iff₀ (exampleRadius_pos hR k)]
  set E := cexp (I * (y 1).re) with hE
  have hE1 : ‖E‖ = 1 := by rw [hE, mul_comm, Complex.norm_exp_ofReal_mul_I]
  set q := I * y 0 * E with hq
  have hqn : ‖q‖ = ‖y 0‖ := by rw [hq, norm_mul, norm_mul, norm_I, one_mul, hE1, mul_one]
  set t : ℂ := -(δ / 2 : ℝ) * q with ht
  have htn : ‖t‖ = δ / 2 * ‖y 0‖ := by
    rw [ht, norm_mul, norm_neg, Complex.norm_of_nonneg (by positivity), hqn]
  refine ⟨!₂[1, t], by simp, ?_⟩
  have e0 : (!₂[1, t] : Cn 2) 0 = 1 := by simp
  have e1 : (!₂[1, t] : Cn 2) 1 = t := by simp
  rw [levi_exampleWeight_of_eq hR (weight_eventuallyEq_of_disc hR δ h), ← hyd,
    levi_exampleBump hy, norm_sq_vec, e0, e1, ← hE, ← hq, mul_one, htn]
  have h1 : (q * conj t).re = -(δ / 2) * ‖y 0‖ ^ 2 := by
    have : q * conj t = ((-(δ / 2) * ‖y 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [ht, map_mul, map_neg, conj_ofReal, mul_left_comm, mul_conj, normSq_eq_norm_sq, hqn]
      push_cast
      ring
    rw [this, ofReal_re]
  have h2 : -(‖y 0‖ ^ 2) ≤ (y 0 ^ 2 * E).re := by
    have := (abs_le.1 (abs_re_le_norm (y 0 ^ 2 * E))).1
    rwa [norm_mul, norm_pow, hE1, mul_one] at this
  rw [h1]
  have h3 : 1 / 4 ≤ ‖y 0‖ ^ 2 := by nlinarith
  have h4 : ‖y 0‖ ^ 2 ≤ 9 / 4 := by nlinarith [norm_nonneg (y 0)]
  have h5 : (δ / 2 * ‖y 0‖) ^ 2 / 2 * -(y 0 ^ 2 * E).re ≤
      (δ / 2 * ‖y 0‖) ^ 2 / 2 * (9 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 := mul_le_mul_of_nonneg_left h5 hδ
  have h7 := mul_le_mul_of_nonneg_right hδ' (by positivity : 0 ≤ δ ^ 2 * ‖y 0‖ ^ 2)
  have h8 := mul_le_mul_of_nonneg_left h3 (sq_nonneg δ)
  nlinarith

/-! ### The mass of the balls -/

/-- The rotation `(z, w) ↦ (u z, w)`. -/
private def exampleLinear (u : Circle) : Cn 2 ≃ₗᵢ[ℝ] Cn 2 :=
  LinearIsometryEquiv.piLpCongrRight 2 ![rotation u, LinearIsometryEquiv.refl ℝ ℂ]

/-- The rotation `(z, w) ↦ (a + u (z - a), w)` about the point `c`. -/
private def exampleRotation (u : Circle) (c : Cn 2) : Cn 2 ≃ᵢ Cn 2 :=
  ((IsometryEquiv.addRight (-c)).trans (exampleLinear u).toIsometryEquiv).trans
    (IsometryEquiv.addRight c)

private theorem measurePreserving_exampleRotation (u : Circle) (c : Cn 2) :
    MeasurePreserving (exampleRotation u c) := by
  have h := (measurePreserving_add_right volume c).comp
    ((exampleLinear u).measurePreserving.comp (measurePreserving_add_right volume (-c)))
  exact h

private theorem exampleRotation_self (u : Circle) (c : Cn 2) : exampleRotation u c c = c := by
  have h : exampleRotation u c c = exampleLinear u (c + -c) + c := rfl
  rw [h, add_neg_cancel, map_zero, zero_add]

private theorem exampleMap_rotation (u : Circle) (R : ℝ) (k : ℕ) (x : Cn 2) :
    exampleMap R k (exampleRotation u (examplePole R k) x) 0 = u * exampleMap R k x 0 ∧
      exampleMap R k (exampleRotation u (examplePole R k) x) 1 = exampleMap R k x 1 := by
  have h0 : exampleRotation u (examplePole R k) x 0 =
      u * (x 0 - exampleCentre R k) + exampleCentre R k := by
    simp [exampleRotation, exampleLinear, examplePole, sub_eq_add_neg]
    ring
  have h1 : exampleRotation u (examplePole R k) x 1 = x 1 := by
    simp [exampleRotation, exampleLinear, examplePole]
  constructor
  · simp only [exampleMap, examplePole, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply,
      smul_eq_mul]
    rw [← examplePole, h0]
    simp only [↓reduceIte]
    ring
  · simp only [exampleMap, PiLp.smul_apply, PiLp.sub_apply]
    rw [h1]

private theorem setIntegral_levi_exampleMap {R : ℝ} (hR : 0 < R) (k : ℕ) (v : Cn 2) :
    ∫ x in ball (examplePole R k) (exampleRadius R k),
      levi exampleBump (exampleMap R k x) v = 0 := by
  set c := examplePole R k with hc
  set B := ball c (exampleRadius R k)
  set g : Cn 2 → ℝ := fun x ↦ levi exampleBump (exampleMap R k x) v with hg
  set u : Circle := ⟨I, by simp [Submonoid.unitSphere]⟩
  have hgc : Continuous g :=
    (continuous_levi (contDiff_infty.1 contDiff_exampleBump 2) v).comp
      ((continuous_id.sub continuous_const).const_smul (((exampleRadius R k)⁻¹ : ℝ) : ℂ))
  have hint (n : ℕ) : IntegrableOn (fun x ↦ g (exampleRotation (u ^ n) c x)) B :=
    (((hgc.comp (exampleRotation (u ^ n) c).continuous).continuousOn.integrableOn_compact
      (isCompact_closedBall c (exampleRadius R k))).mono_set ball_subset_closedBall)
  have hinv (n : ℕ) : ∫ x in B, g (exampleRotation (u ^ n) c x) = ∫ x in B, g x := by
    have h : exampleRotation (u ^ n) c ⁻¹' B = B := by
      have := (exampleRotation (u ^ n) c).preimage_ball c (exampleRadius R k)
      rwa [show (exampleRotation (u ^ n) c).symm c = c from
        (IsometryEquiv.symm_apply_eq _).2 (exampleRotation_self _ _).symm] at this
    have h2 := (measurePreserving_exampleRotation (u ^ n) c).setIntegral_preimage_emb
      (exampleRotation (u ^ n) c).toHomeomorph.measurableEmbedding g B
    rwa [h] at h2
  have hsum : ∀ x ∈ B, ∑ n ∈ Finset.range 4, g (exampleRotation (u ^ n) c x) = 0 := by
    intro x hx
    have hy : ‖exampleMap R k x 0‖ < 3 / 2 := by
      rw [norm_exampleMap_zero hR, div_lt_iff₀ (exampleRadius_pos hR k)]
      have h1 := (PiLp.dist_apply_le x c 0).trans_lt (mem_ball.1 hx)
      have h2 : c 0 = exampleCentre R k := by simp [hc, examplePole]
      rw [h2] at h1
      linarith [exampleRadius_pos hR k]
    have hval (n : ℕ) : g (exampleRotation (u ^ n) c x) =
        2 * (I ^ n * (I * exampleMap R k x 0 * cexp (I * (exampleMap R k x 1).re) * v 0 *
          conj (v 1))).re - ‖v 1‖ ^ 2 / 2 *
          ((I ^ n) ^ 2 * (exampleMap R k x 0 ^ 2 * cexp (I * (exampleMap R k x 1).re))).re := by
      obtain ⟨h0, h1⟩ := exampleMap_rotation (u ^ n) R k x
      rw [← hc] at h0 h1
      have hun : ((u ^ n : Circle) : ℂ) = I ^ n := by rw [Circle.coe_pow]
      rw [hun] at h0
      have hn : ‖exampleMap R k (exampleRotation (u ^ n) c x) 0‖ < 3 / 2 := by
        rwa [h0, norm_mul, norm_pow, norm_I, one_pow, one_mul]
      simp only [hg]
      rw [levi_exampleBump hn, h0, h1]
      ring_nf
    simp only [hval, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, I_sq,
      I_pow_three, one_mul, neg_mul, neg_re, one_pow, neg_sq]
    ring
  have h4 : ∑ n ∈ Finset.range 4, ∫ x in B, g (exampleRotation (u ^ n) c x) = 0 := by
    rw [← integral_finsetSum _ fun n _ ↦ hint n]
    exact setIntegral_eq_zero_of_forall_eq_zero hsum
  simp only [hinv, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  exact (mul_eq_zero.1 h4).resolve_left (by norm_num)

private theorem leviMass_exampleWeight {R δ C : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) (hδC : δ * C ≤ 1 / 2)
    (hC : ∀ y v : Cn 2, |levi exampleBump y v| ≤ C * ‖v‖ ^ 2) (k : ℕ) (v : Cn 2) :
    leviMass (exampleWeight δ R) (examplePole R k) (exampleRadius R k) v =
      ENNReal.ofReal (‖v‖ ^ 2) * volume (ball (examplePole R k) (exampleRadius R k)) := by
  have h2 : ContDiff ℝ 2 (exampleWeight δ R) := contDiff_infty.1 (contDiff_exampleWeight hR δ) 2
  have h0 (x u : Cn 2) : 0 ≤ levi (exampleWeight δ R) x u :=
    le_trans (by positivity) (levi_exampleWeight_mem hR hδ hδC hC x u).1
  set c := examplePole R k with hc
  set B := ball c (exampleRadius R k) with hB
  have hcont : Continuous fun x ↦ levi (exampleWeight δ R) x v := continuous_levi h2 v
  have hint : IntegrableOn (fun x ↦ levi (exampleWeight δ R) x v) B :=
    (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall c (exampleRadius R k))).mono_set ball_subset_closedBall
  rw [leviMass_eq_lintegral h2 h0, ← hB,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ h0 x v)]
  have heq : EqOn (fun x ↦ levi (exampleWeight δ R) x v)
      (fun x ↦ ‖v‖ ^ 2 + δ * levi exampleBump (exampleMap R k x) v) B := by
    intro x hx
    have h1 := (PiLp.dist_apply_le x c 0).trans_lt (mem_ball.1 hx)
    have h3 : c 0 = exampleCentre R k := by simp [hc, examplePole]
    rw [h3] at h1
    exact levi_exampleWeight_of_eq hR
      (weight_eventuallyEq_of_disc hR δ (by linarith [exampleRadius_pos hR k])) v
  have hgc : Continuous fun x ↦ levi exampleBump (exampleMap R k x) v :=
    (continuous_levi (contDiff_infty.1 contDiff_exampleBump 2) v).comp
      ((continuous_id.sub continuous_const).const_smul (((exampleRadius R k)⁻¹ : ℝ) : ℂ))
  have hgi : IntegrableOn (fun x ↦ levi exampleBump (exampleMap R k x) v) B :=
    (hgc.continuousOn.integrableOn_compact
      (isCompact_closedBall c (exampleRadius R k))).mono_set ball_subset_closedBall
  have hfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  rw [setIntegral_congr_fun measurableSet_ball heq,
    integral_add (integrableOn_const hfin) (hgi.const_mul δ), integral_const_mul,
    setIntegral_levi_exampleMap hR, mul_zero, add_zero, setIntegral_const, smul_eq_mul,
    mul_comm, ENNReal.ofReal_mul (sq_nonneg _), ofReal_measureReal hfin]

/-- The weight of the example. The number `κ` does not depend on the scale `R`. The minimum of the
Levi form over the vectors with first coordinate `1` is at most `3/2`, at most `1` near the points
`a_k`, and at most `1 - κ` on an annulus around them; the Levi mass of the ball `B((a_k, 0), R_k)`
is that of `|z|² + |w|²`. -/
theorem exists_example_weight : ∃ κ : ℝ, 0 < κ ∧ ∀ R : ℝ, 0 < R → ∃ φ : Cn 2 → ℝ,
    ContDiff ℝ ∞ φ ∧ IsWeight (1 / 2) (3 / 2) φ ∧
    (∀ x : Cn 2, ∃ v : Cn 2, v 0 = 1 ∧ levi φ x v ≤ 3 / 2) ∧
    (∀ (k : ℕ) (x : Cn 2), dist (x 0) (exampleCentre R k) < 3 / 2 * exampleRadius R k →
      ∃ v : Cn 2, v 0 = 1 ∧ levi φ x v ≤ 1) ∧
    (∀ (k : ℕ) (x : Cn 2), 1 / 2 * exampleRadius R k ≤ dist (x 0) (exampleCentre R k) →
      dist (x 0) (exampleCentre R k) < 3 / 2 * exampleRadius R k →
      ∃ v : Cn 2, v 0 = 1 ∧ levi φ x v ≤ 1 - κ) ∧
    ∀ (k : ℕ) (v : Cn 2),
      leviMass φ (EuclideanSpace.single 0 (exampleCentre R k)) (exampleRadius R k) v =
        ENNReal.ofReal (‖v‖ ^ 2) *
          volume (ball (EuclideanSpace.single 0 (exampleCentre R k) : Cn 2)
            (exampleRadius R k)) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_levi_exampleBump_le
  set δ : ℝ := min (1 / (2 * C)) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ' : δ ≤ 1 / 2 := min_le_right _ _
  have hδC : δ * C ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hC0.le).trans_eq ?_
    field_simp
  refine ⟨δ ^ 2 / 8, by positivity, fun R hR ↦ ?_⟩
  have h2 : ContDiff ℝ 2 (exampleWeight δ R) := contDiff_infty.1 (contDiff_exampleWeight hR δ) 2
  have hmem := levi_exampleWeight_mem hR hδ.le hδC hC
  refine ⟨exampleWeight δ R, contDiff_exampleWeight hR δ,
    (isWeight_iff_of_contDiff h2).2 ⟨by norm_num, hmem⟩, fun x ↦ ?_,
    fun k x h ↦ exists_levi_le_one hR h, fun k x h' h ↦ exists_levi_le_sub hR hδ.le hδ' h' h,
    leviMass_exampleWeight hR hδ.le hδC hC⟩
  refine ⟨!₂[1, 0], by simp, (hmem x _).2.trans_eq ?_⟩
  rw [norm_sq_vec, norm_zero]
  ring

end FH
