/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Omitted.ExampleWeight
public import FockHypersurfaces.Omitted.ExampleSequence
public import FockHypersurfaces.Sequences.Density
public import FockHypersurfaces.Sequences.Schur

/-!
# The condition of Theorem 2 is not necessary

The example of NOTEBOOK N-35; see `blueprint/M21_Omitted.md`, part E.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace FH

/-- The number of points of the example near the point `γ` of the lattice. -/
private noncomputable def exampleNumber (R : ℝ) (N : ℕ) (γ : ℂ) : ℕ := by
  classical
  exact if ∃ k, 3 / 4 * exampleRadius R k ≤ dist γ (exampleCentre R k) ∧
      dist γ (exampleCentre R k) ≤ 5 / 4 * exampleRadius R k then N - 1
    else if ∃ k, dist γ (exampleCentre R k) < 3 / 4 * exampleRadius R k then N else 2 * N

private theorem exampleNumber_le (R : ℝ) (N : ℕ) (γ : ℂ) : exampleNumber R N γ ≤ 2 * N := by
  unfold exampleNumber
  split_ifs <;> lia

private theorem exampleNumber_le_of_near {R : ℝ} {N : ℕ} {γ : ℂ} {k : ℕ}
    (h : dist γ (exampleCentre R k) ≤ 5 / 4 * exampleRadius R k) : exampleNumber R N γ ≤ N := by
  unfold exampleNumber
  split_ifs with h1 h2
  · lia
  · lia
  · rcases lt_or_ge (dist γ (exampleCentre R k)) (3 / 4 * exampleRadius R k) with h3 | h3
    · exact absurd ⟨k, h3⟩ h2
    · exact absurd ⟨k, h3, h⟩ h1

private theorem exampleNumber_le_of_annulus {R : ℝ} {N : ℕ} {γ : ℂ} {k : ℕ}
    (h : 3 / 4 * exampleRadius R k ≤ dist γ (exampleCentre R k))
    (h' : dist γ (exampleCentre R k) ≤ 5 / 4 * exampleRadius R k) :
    exampleNumber R N γ ≤ N - 1 := by
  unfold exampleNumber
  rw [ite_eq_left ⟨k, h, h'⟩]

/-- The points of the lattice near `x 0` have enough points of the sequence. -/
private theorem det_le_exampleNumber {R κ r : ℝ} {N : ℕ} {φ : Cn 2 → ℝ} (hR : 0 < R)
    (hrR : r < R / 4) (hκN : 1 ≤ κ * N) (hφ : IsWeight (1 / 2) (3 / 2) φ) (hφ2 : ContDiff ℝ 2 φ)
    (h32 : ∀ x : Cn 2, ∃ v : Cn 2, v 0 = 1 ∧ levi φ x v ≤ 3 / 2)
    (h1 : ∀ (k : ℕ) (x : Cn 2), dist (x 0) (exampleCentre R k) < 3 / 2 * exampleRadius R k →
      ∃ v : Cn 2, v 0 = 1 ∧ levi φ x v ≤ 1)
    (hκ : ∀ (k : ℕ) (x : Cn 2), 1 / 2 * exampleRadius R k ≤ dist (x 0) (exampleCentre R k) →
      dist (x 0) (exampleCentre R k) < 3 / 2 * exampleRadius R k →
      ∃ v : Cn 2, v 0 = 1 ∧ levi φ x v ≤ 1 - κ)
    (x : Cn 2) (γ : ℂ) (hγ : dist γ (x 0) < r) :
    N * ((leviMatrix φ x).det.re / (leviMatrix φ x 1 1).re) ≤ exampleNumber R N γ := by
  set S := (leviMatrix φ x).det.re / (leviMatrix φ x 1 1).re
  have hS (g : ℝ) (h : ∃ v : Cn 2, v 0 = 1 ∧ levi φ x v ≤ g) : S ≤ g := by
    obtain ⟨v, hv, hle⟩ := h
    have := (levi_schur hφ hφ2 x).2.2.1 v
    rw [hv, norm_one, one_pow, mul_one] at this
    exact this.trans hle
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have htri := dist_triangle (x 0) γ
  have htri' := dist_triangle γ (x 0)
  rw [dist_comm (x 0) γ] at htri
  unfold exampleNumber
  split_ifs with ha hb
  · obtain ⟨k, hk1, hk2⟩ := ha
    have hRk := le_exampleRadius hR.le k
    have h3 := hS _ (hκ k x (by linarith [htri' (exampleCentre R k)])
      (by linarith [htri (exampleCentre R k)]))
    have hN1 : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · rw [h, Nat.cast_zero, mul_zero] at hκN
        linarith
      · exact h
    rw [Nat.cast_sub hN1, Nat.cast_one]
    refine (mul_le_mul_of_nonneg_left h3 hN).trans ?_
    linear_combination hκN
  · obtain ⟨k, hk⟩ := hb
    have hRk := le_exampleRadius hR.le k
    have h3 := hS _ (h1 k x (by linarith [htri (exampleCentre R k)]))
    exact (mul_le_mul_of_nonneg_left h3 hN).trans_eq (mul_one _)
  · have h3 := hS _ (h32 x)
    push_cast
    exact (mul_le_mul_of_nonneg_left h3 hN).trans (by linarith)

/-- The volume of the balls of `ℂ²`. -/
private theorem volume_ball_cnTwo (c : Cn 2) {t : ℝ} (ht : 0 < t) :
    volume (ball c t) = ENNReal.ofReal (t ^ 4) * volume (ball (0 : Cn 2) 1) := by
  have h4 : Module.finrank ℝ (Cn 2) = 4 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  rw [Measure.addHaar_ball_of_pos volume c ht, h4]

/-- The number of points near `z`, where `z` is in the disc of the large ball. -/
private theorem count_le_of_near {R ρ r s w : ℝ} {N : ℕ} {Γ : Set ℂ} {k : ℕ} (hR : 0 < R)
    (hρ : ρ = exampleRadius R k) (hrR : 2 * r + s ≤ R / 4)
    (hcount : ∀ (z : ℂ) (n : ℕ), (∀ γ ∈ lattice s ∩ ball z (r + s), exampleNumber R N γ ≤ n) →
      count Γ z r ≤ n * w)
    {z : ℂ} (hz : dist z (exampleCentre R k) < ρ + r) : count Γ z r ≤ N * w := by
  refine hcount _ _ fun γ hγ ↦ exampleNumber_le_of_near (k := k) ?_
  have hρR : R ≤ ρ := hρ ▸ le_exampleRadius hR.le k
  have := dist_triangle γ z (exampleCentre R k)
  have := mem_ball.1 hγ.2
  rw [← hρ]
  linarith

/-- The number of points near `z`, where `z` is in a small disc inside the annulus. -/
private theorem count_le_of_annulus {R ρ r s w : ℝ} {N : ℕ} {Γ : Set ℂ} {k : ℕ} (hR : 0 < R)
    (hρ : ρ = exampleRadius R k) (hrs : r + s ≤ R / 16)
    (hcount : ∀ (z : ℂ) (n : ℕ), (∀ γ ∈ lattice s ∩ ball z (r + s), exampleNumber R N γ ≤ n) →
      count Γ z r ≤ n * w)
    {z : ℂ} (hz : dist z (exampleCentre R k + (7 / 8 * ρ : ℝ)) < ρ / 16) :
    count Γ z r ≤ (N - 1 : ℕ) * w := by
  refine hcount _ _ fun γ hγ ↦ ?_
  have hρR : R ≤ ρ := hρ ▸ le_exampleRadius hR.le k
  set b := exampleCentre R k + (7 / 8 * ρ : ℝ) with hb
  have h3 : dist b (exampleCentre R k) = 7 / 8 * ρ := by
    have : 0 < ρ := hR.trans_le hρR
    rw [hb, dist_self_add_left, Complex.norm_of_nonneg (by positivity)]
  have h5 := mem_ball.1 hγ.2
  have t1 := dist_triangle γ z (exampleCentre R k)
  have t2 := dist_triangle z b (exampleCentre R k)
  have t3 := dist_triangle b z (exampleCentre R k)
  have t4 := dist_triangle z γ (exampleCentre R k)
  rw [dist_comm b z] at t3
  rw [dist_comm z γ] at t4
  refine exampleNumber_le_of_annulus (k := k) ?_ ?_ <;> rw [← hρ] <;> linarith

/-- The bound of the integral of the counting function over the enlarged ball. -/
private theorem lintegral_count_le {R ρ r s w : ℝ} {N : ℕ} {Γ : Set ℂ} {k : ℕ} (hs : 0 < s)
    (hr : 0 ≤ r) (hN : 1 ≤ N) (hw : w = Real.pi * (r + 2 * s) ^ 2 / s ^ 2) (hR : 0 < R)
    (hρ : ρ = exampleRadius R k) (hrR : 2 * r + s ≤ R / 4) (hrs : r + s ≤ R / 16)
    (hup : ∀ (z : ℂ) (n : ℕ), (∀ γ ∈ lattice s ∩ ball z (r + s), exampleNumber R N γ ≤ n) →
      s ^ 2 * count Γ z r ≤ n * (Real.pi * (r + 2 * s) ^ 2)) :
    ∫⁻ x in ball (EuclideanSpace.single 0 (exampleCentre R k) : Cn 2) (ρ + r),
        ENNReal.ofReal (count Γ (x 0) r) ≤
      ENNReal.ofReal (w * (N * (ρ + r) ^ 4 - (ρ / 16) ^ 4)) * volume (ball (0 : Cn 2) 1) := by
  set a : Cn 2 := EuclideanSpace.single 0 (exampleCentre R k) with ha
  set b : Cn 2 := EuclideanSpace.single 0 (exampleCentre R k + (7 / 8 * ρ : ℝ)) with hb
  set V := volume (ball (0 : Cn 2) 1)
  have hρR : R ≤ ρ := hρ ▸ le_exampleRadius hR.le k
  have hρ0 : 0 < ρ := hR.trans_le hρR
  have hw0 : 0 ≤ w := by
    rw [hw]
    positivity
  have hcount (z : ℂ) (n : ℕ)
      (h : ∀ γ ∈ lattice s ∩ ball z (r + s), exampleNumber R N γ ≤ n) :
      count Γ z r ≤ n * w := by
    rw [hw, mul_div_assoc', le_div_iff₀ (pow_pos hs 2), mul_comm]
    exact hup z n h
  have ha0 : a 0 = exampleCentre R k := by simp [ha]
  have hb0 : b 0 = exampleCentre R k + (7 / 8 * ρ : ℝ) := by simp [hb]
  have hab : dist b a = 7 / 8 * ρ := by
    rw [ha, hb, PiLp.dist_single_same, dist_self_add_left, Complex.norm_of_nonneg (by positivity)]
  have hsub : ball b (ρ / 16) ⊆ ball a (ρ + r) := by
    refine ball_subset_ball' ?_
    rw [hab]
    linarith
  have hpt (x : Cn 2) (hx : x ∈ ball a (ρ + r)) :
      ENNReal.ofReal (count Γ (x 0) r) +
        (ball b (ρ / 16)).indicator (fun _ ↦ ENNReal.ofReal w) x ≤ ENNReal.ofReal (N * w) := by
    have h1 := (PiLp.dist_apply_le x a 0).trans_lt (mem_ball.1 hx)
    rw [ha0] at h1
    by_cases hxb : x ∈ ball b (ρ / 16)
    swap
    · rw [indicator_of_notMem hxb, add_zero]
      exact ENNReal.ofReal_le_ofReal (count_le_of_near hR hρ hrR hcount h1)
    rw [indicator_of_mem hxb]
    have h2 := (PiLp.dist_apply_le x b 0).trans_lt (mem_ball.1 hxb)
    rw [hb0] at h2
    refine (add_le_add (ENNReal.ofReal_le_ofReal
      (count_le_of_annulus hR hρ hrs hcount h2)) le_rfl).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hw0) hw0, Nat.cast_sub hN,
      Nat.cast_one]
    ring_nf
  have hint := setLIntegral_mono (μ := volume) measurable_const hpt
  rw [setLIntegral_const, lintegral_add_right _
    (measurable_const.indicator measurableSet_ball), setLIntegral_indicator measurableSet_ball,
    inter_eq_left.2 hsub, setLIntegral_const, volume_ball_cnTwo b (by positivity),
    volume_ball_cnTwo a (by linarith)] at hint
  refine ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (w * (ρ / 16) ^ 4) * V)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) ?_
  rw [ENNReal.ofReal_mul hw0, mul_assoc]
  refine hint.trans_eq ?_
  have h16 : (ρ / 16) ^ 4 ≤ N * (ρ + r) ^ 4 :=
    (pow_le_pow_left₀ (by positivity) (by linarith) 4).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hN))
  simp only [← mul_assoc]
  rw [← add_mul, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ N * w),
    ← ENNReal.ofReal_mul hw0,
    ← ENNReal.ofReal_add (mul_nonneg hw0 (sub_nonneg.2 h16)) (by positivity)]
  congr 2
  ring

/-- The arithmetic of the bound of the density. -/
private theorem density_arithmetic {R ρ r s c q η w : ℝ} {N : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hR : 0 < R) (hρR : R ≤ ρ) (hN : 1 ≤ N) (hw : w = Real.pi * (r + 2 * s) ^ 2 / s ^ 2)
    (hsq : 2 * (1 + c) * s ^ 2 = Real.pi * N) (hη : η * (65536 * N) = 1) (hc : 0 ≤ c)
    (hRr : (1 + r / R) ^ 4 ≤ 1 + η / 2) (hq : (1 + c) * (1 + 2 * s / r) ^ 2 * (1 - η / 2) ≤ q) :
    Real.pi / 2 * (w * (N * (ρ + r) ^ 4 - (ρ / 16) ^ 4) / (Real.pi * r ^ 2)) ≤ q * ρ ^ 4 := by
  have hρ0 : 0 < ρ := hR.trans_le hρR
  have e1 : Real.pi / 2 * (w * (N * (ρ + r) ^ 4 - (ρ / 16) ^ 4) / (Real.pi * r ^ 2)) =
      (1 + c) * (1 + 2 * s / r) ^ 2 * ((1 + r / ρ) ^ 4 - η) * ρ ^ 4 := by
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hN)
    have eπ : Real.pi = 2 * (1 + c) * s ^ 2 / N := by
      rw [hsq, mul_div_cancel_right₀ _ hN0]
    have eη : η = 1 / (65536 * N) := by
      rw [eq_div_iff (mul_ne_zero (by norm_num) hN0)]
      exact hη
    have ew : w / (Real.pi * r ^ 2) = (r + 2 * s) ^ 2 / (s ^ 2 * r ^ 2) := by
      rw [hw]
      field_simp
    rw [show Real.pi / 2 * (w * (N * (ρ + r) ^ 4 - (ρ / 16) ^ 4) / (Real.pi * r ^ 2)) =
      Real.pi / 2 * (w / (Real.pi * r ^ 2)) * (N * (ρ + r) ^ 4 - (ρ / 16) ^ 4) by ring, ew,
      eπ, eη]
    field_simp
    ring
  rw [e1]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hq) (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) (sq_nonneg _))
  have h2 : (1 + r / ρ) ^ 4 ≤ (1 + r / R) ^ 4 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    gcongr
  linarith

/-- The lengths of the sections of the ball `B((a_k, 0), ρ)`. -/
private theorem tsum_sections_example_le {R ρ r s w : ℝ} {N : ℕ} {Γ : Set ℂ} {k : ℕ} {δ : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hN : 1 ≤ N) (hw : w = Real.pi * (r + 2 * s) ^ 2 / s ^ 2)
    (hR : 0 < R) (hρ : ρ = exampleRadius R k) (hrR : 2 * r + s ≤ R / 4) (hrs : r + s ≤ R / 16)
    (hΓ : IsSeparated δ Γ)
    (hup : ∀ (z : ℂ) (n : ℕ), (∀ γ ∈ lattice s ∩ ball z (r + s), exampleNumber R N γ ≤ n) →
      s ^ 2 * count Γ z r ≤ n * (Real.pi * (r + 2 * s) ^ 2)) :
    ∑' γ : Γ, ∫⁻ ζ, (ball (EuclideanSpace.single 0 (exampleCentre R k) : Cn 2) ρ).indicator 1
        (cnPair ((γ : ℂ), ζ)) ≤
      ENNReal.ofReal (w * (N * (ρ + r) ^ 4 - (ρ / 16) ^ 4) / (Real.pi * r ^ 2)) *
        volume (ball (0 : Cn 2) 1) := by
  have hπr : 0 < Real.pi * r ^ 2 := mul_pos Real.pi_pos (pow_pos hr 2)
  have h2 := (tsum_sections_le (ρ := ρ) hr hΓ
    (EuclideanSpace.single 0 (exampleCentre R k))).trans
    (lintegral_count_le hs hr.le hN hw hR hρ hrR hrs hup)
  rw [mul_comm] at h2
  rw [ENNReal.ofReal_div_of_pos hπr, ENNReal.mul_comm_div, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hπr).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
  exact h2

/-- The density of the example on the balls `B((a_k, 0), R_k)`. -/
private theorem density_example_le {R ρ r s c q η : ℝ} {N : ℕ} {Γ : Set ℂ} {σ : ℂ → ℂ}
    {φ : Cn 2 → ℝ} {k : ℕ} {δ : ℝ} (hs : 0 < s) (hr : 0 < r) (hN : 1 ≤ N) (hR : 0 < R)
    (hρ : ρ = exampleRadius R k) (hrR : 2 * r + s ≤ R / 4) (hrs : r + s ≤ R / 16)
    (hΓ : IsSeparated δ Γ) (hσ : Differentiable ℂ σ) (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ)
    (h1 : ∀ z ∈ Γ, deriv σ z ≠ 0)
    (hup : ∀ (z : ℂ) (n : ℕ), (∀ γ ∈ lattice s ∩ ball z (r + s), exampleNumber R N γ ≤ n) →
      s ^ 2 * count Γ z r ≤ n * (Real.pi * (r + 2 * s) ^ 2))
    (hmass : ∀ v : Cn 2, leviMass φ (EuclideanSpace.single 0 (exampleCentre R k)) ρ v =
      ENNReal.ofReal (‖v‖ ^ 2) *
        volume (ball (EuclideanSpace.single 0 (exampleCentre R k) : Cn 2) ρ))
    (hsq : 2 * (1 + c) * s ^ 2 = Real.pi * N) (hη : η * (65536 * N) = 1) (hc : 0 ≤ c)
    (hRr : (1 + r / R) ^ 4 ≤ 1 + η / 2) (hq : (1 + c) * (1 + 2 * s / r) ^ 2 * (1 - η / 2) ≤ q) :
    density φ (fun x : Cn 2 ↦ σ (x 0)) (EuclideanSpace.single 0 (exampleCentre R k)) ρ ≤
      ENNReal.ofReal q := by
  set a : Cn 2 := EuclideanSpace.single 0 (exampleCentre R k) with ha
  set V := volume (ball (0 : Cn 2) 1)
  set w := Real.pi * (r + 2 * s) ^ 2 / s ^ 2 with hw
  have hρR : R ≤ ρ := hρ ▸ le_exampleRadius hR.le k
  have hρ0 : 0 < ρ := hR.trans_le hρR
  have : 0 ≤ w := by positivity
  have hq0 : 0 ≤ q := by
    refine le_trans (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) ?_) hq
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hXle := tsum_sections_example_le hs hr hN hw hR hρ hrR hrs hΓ hup
  rw [← ha] at hXle
  have hreal := density_arithmetic hr hs hR hρR hN hw hsq hη hc hRr hq
  refine iSup₂_le fun v _ ↦ ENNReal.div_le_of_le_mul ?_
  rw [hmass, volume_ball_cnTwo a hρ0]
  refine iSup_le fun χ ↦ iSup_le fun hχ ↦ iSup_le fun hχ0 ↦ ?_
  have hχu : IsTest univ χ := ⟨hχ.contDiff, hχ.hasCompactSupport, subset_univ _⟩
  rw [integral_log_norm_mul_levi_two hΓ hσ h0 h1 hχu v,
    ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le v 0) 2) (by positivity)))
    ((ofReal_tsum_integral_le hχ hχ0 Γ).trans hXle)).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_mul (mul_nonneg hq0 (sq_nonneg _))]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) V
  refine le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_right hreal (sq_nonneg ‖v‖)).trans_eq
    (by ring))

/-- Condition (10) at a point, from the number of points of the sequence near it. -/
private theorem sampling_condition_example {r s c N : ℝ} {φ : Cn 2 → ℝ} {Γ : Set ℂ}
    {ν : ℂ → ℕ} (hs : 0 < s) (hr : 0 < r)
    (hsq : 2 * (1 + c) * s ^ 2 = Real.pi * N)
    (hlow : 1 + c / 2 ≤ (1 + c) * (1 - 2 * s / r) ^ 2) (hφ : IsWeight (1 / 2) (3 / 2) φ)
    (hφ2 : ContDiff ℝ 2 φ) (x : Cn 2)
    (hcl : ∀ n : ℕ, (∀ γ ∈ lattice s ∩ ball (x 0) (r - s), n ≤ ν γ) →
      n * (Real.pi * (r - 2 * s) ^ 2) ≤ s ^ 2 * count Γ (x 0) r)
    (hν : ∀ γ : ℂ, dist γ (x 0) < r →
      N * ((leviMatrix φ x).det.re / (leviMatrix φ x 1 1).re) ≤ ν γ) :
    (1 + c / 2) * (leviMatrix φ x).det.re ≤
      count Γ (x 0) r / (2 * r ^ 2) * (leviMatrix φ x 1 1).re := by
  obtain ⟨hH, -, -⟩ := levi_schur hφ hφ2 x
  set H := (leviMatrix φ x 1 1).re
  set S := (leviMatrix φ x).det.re / H
  have hH0 : 0 < H := lt_of_lt_of_le (by norm_num) hH.1
  have hS0 : 0 ≤ S := le_trans (by norm_num) (levi_schur hφ hφ2 x).2.1
  have h2 := hcl ⌈N * S⌉₊ fun γ hγ ↦ by
    refine Nat.ceil_le.2 (hν γ ?_)
    exact (mem_ball.1 hγ.2).trans_le (sub_le_self r hs.le)
  have h3 : N * S * (Real.pi * (r - 2 * s) ^ 2) ≤ s ^ 2 * count Γ (x 0) r :=
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)).trans h2
  have h4 : (1 + c / 2) * S ≤ count Γ (x 0) r / (2 * r ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ (pow_pos hs 2)
    refine le_trans ?_ h3
    have e : (1 + c) * (1 - 2 * s / r) ^ 2 * (2 * s ^ 2 * r ^ 2) =
        N * (Real.pi * (r - 2 * s) ^ 2) := by
      have e1 : (1 - 2 * s / r) * r = r - 2 * s := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hr.ne']
      linear_combination (r - 2 * s) ^ 2 * hsq +
        2 * s ^ 2 * (1 + c) * ((1 - 2 * s / r) * r + (r - 2 * s)) * e1
    have h5 := mul_le_mul_of_nonneg_right hlow
      (by positivity : 0 ≤ S * (2 * s ^ 2 * r ^ 2))
    linear_combination h5 + S * e
  have h6 : S * H = (leviMatrix φ x).det.re := div_mul_cancel₀ _ hH0.ne'
  rw [← h6, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h4 hH0.le

/-- The choice of the scale `r` and then of `R`. -/
private theorem exists_example_scales {s c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hcη : (1 + c) * (1 - η / 2) < 1 - η / 4) :
    ∃ r R : ℝ, 0 < r ∧ 0 < R ∧ 2 * s ≤ r ∧ r < R / 4 ∧ 2 * r + s ≤ R / 4 ∧ r + s ≤ R / 16 ∧
      1 + c / 2 ≤ (1 + c) * (1 - 2 * s / r) ^ 2 ∧
      (1 + c) * (1 + 2 * s / r) ^ 2 * (1 - η / 2) ≤ 1 - η / 4 ∧
      (1 + r / R) ^ 4 ≤ 1 + η / 2 := by
  have h0 (a : ℝ) : Tendsto (fun r : ℝ ↦ a / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h1 : ∀ᶠ r : ℝ in atTop, 1 + c / 2 < (1 + c) * (1 - 2 * s / r) ^ 2 := by
    have h := (((h0 (2 * s)).const_sub 1).pow 2).const_mul (1 + c)
    rw [sub_zero, one_pow, mul_one] at h
    exact h.eventually_const_lt (by linarith)
  have h2 : ∀ᶠ r : ℝ in atTop, (1 + c) * (1 + 2 * s / r) ^ 2 * (1 - η / 2) < 1 - η / 4 := by
    have h := ((((h0 (2 * s)).const_add 1).pow 2).const_mul (1 + c)).mul_const (1 - η / 2)
    rw [add_zero, one_pow, mul_one] at h
    exact h.eventually_lt_const hcη
  obtain ⟨r, ⟨⟨hr1, hr2⟩, hr0⟩, hrs⟩ :=
    (((h1.and h2).and (eventually_gt_atTop 0)).and (eventually_ge_atTop (2 * s))).exists
  have h3 : ∀ᶠ R : ℝ in atTop, (1 + r / R) ^ 4 < 1 + η / 2 := by
    have h := ((h0 r).const_add 1).pow 4
    rw [add_zero, one_pow] at h
    exact h.eventually_lt_const (by linarith)
  obtain ⟨R, ⟨⟨⟨hR1, hR0⟩, hRa⟩, hRb⟩, hRc⟩ :=
    ((((h3.and (eventually_gt_atTop 0)).and (eventually_gt_atTop (4 * r))).and
      (eventually_ge_atTop (4 * (2 * r + s)))).and (eventually_ge_atTop (16 * (r + s)))).exists
  exact ⟨r, R, hr0, hR0, hrs, by linarith, by linarith, by linarith, hr1.le, hr2.le, hR1.le⟩

/-- For `n = 2` and general weights the condition `D⁻(W) > 1` of Theorem 2 is not necessary for
sampling: there are a smooth weight and a uniformly flat `W` that is sampling for all `0 < p ≤ ∞`,
with `D⁻(W) < 1`. (On p. 82 the necessity is called plausible.) -/
theorem lowerDensity_not_necessary : ∃ (m M ε : ℝ) (φ : Cn 2 → ℝ) (T : Cn 2 → ℂ),
    IsWeight m M φ ∧ ContDiff ℝ ∞ φ ∧ IsDefining T ∧ IsUniformlyFlat ε T ∧
      (∀ p : ℝ≥0∞, p ≠ 0 → IsSampling φ p T) ∧ lowerDensity φ T < 1 := by
  obtain ⟨κ, hκ, Hw⟩ := exists_example_weight
  obtain ⟨N, hN⟩ := exists_nat_ge (max κ⁻¹ 1)
  have hN1 : (1 : ℝ) ≤ N := (le_max_right _ _).trans hN
  have hN1' : 1 ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := one_pos.trans_le hN1
  have hκN : 1 ≤ κ * N := by
    have := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hN) hκ.le
    rwa [mul_inv_cancel₀ hκ.ne'] at this
  set η : ℝ := 1 / (65536 * N) with hηd
  have hη : 0 < η := by positivity
  have hηN : η * (65536 * N) = 1 := div_mul_cancel₀ _ (by positivity)
  have : η ≤ 1 := by
    rw [hηd, div_le_one (by positivity)]
    linarith
  set c : ℝ := η / 4 with hcd
  have hc : 0 < c := by positivity
  set s : ℝ := Real.sqrt (Real.pi * N / (2 * (1 + c))) with hsd
  have hs : 0 < s := Real.sqrt_pos.2 (div_pos (mul_pos Real.pi_pos hN0) (by positivity))
  have hsq : 2 * (1 + c) * s ^ 2 = Real.pi * N := by
    rw [hsd, Real.sq_sqrt (div_nonneg (mul_pos Real.pi_pos hN0).le (by positivity))]
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨r, R, hr, hR, h2s, hrR, hrR', hrs, hlow, hupq, hRr⟩ :=
    exists_example_scales (s := s) hc hη (by rw [hcd]; nlinarith)
  obtain ⟨φ, hφs, hφ, h32, h1φ, hκφ, hmass⟩ := Hw R hR
  have hφ2 : ContDiff ℝ 2 φ := contDiff_infty.1 hφs 2
  obtain ⟨Γ, hΓ, hcl, hcu⟩ :=
    exists_example_points hs (N := N) hN1' _ (exampleNumber_le R N)
  obtain ⟨σ, hσ, h0, h1⟩ := exists_entire_zeros hΓ
  have hT : IsDefining (fun x : Cn 2 ↦ σ (x 0)) := isDefining_coord hσ h0 h1
  have hflat := isUniformlyFlat_coord (n := 1) hΓ hσ h0
  refine ⟨1 / 2, 3 / 2, _, φ, _, hφ, hφs, hT, hflat, fun p hp ↦ ?_, ?_⟩
  · obtain ⟨c', C, ρ, hc', Hdom⟩ := exists_isDominating_lines (m := 1 / 2) (M := 3 / 2)
      (c := c / 2) (r := r) (by norm_num) (by norm_num) (by positivity) hr
    obtain ⟨K, HK⟩ := sampling_of_isDominating 2 (m := 1 / 2) (M := 3 / 2) (C := C) (ρ := ρ)
      hflat.pos hc' hp
    have h10 (x : Cn 2) : (1 + c / 2) * (leviMatrix φ x).det.re ≤
        count Γ (x 0) r / (2 * r ^ 2) * (leviMatrix φ x 1 1).re :=
      sampling_condition_example hs hr hsq hlow hφ hφ2 x (hcl (x 0) r h2s)
        fun γ hγ ↦ det_le_exampleNumber hR hrR hκN hφ hφ2 h32 h1φ hκφ x γ hγ
    obtain ⟨Λ, μ, hdom⟩ := Hdom φ σ Γ _ hφ hφ2 hΓ hσ h0 h1 h10
    exact ⟨K, fun F hF ↦ HK φ Λ _ μ hφ hT hflat hdom F hF⟩
  · have hq : (1 : ℝ) - η / 4 < 1 := by linarith
    refine lt_of_le_of_lt (liminf_le_of_frequently_le' ?_) (ENNReal.ofReal_lt_one.2 hq)
    have hR_top : Tendsto (exampleRadius R) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hR
    refine hR_top.frequently (Frequently.of_forall fun k ↦ iInf_le_of_le
      (EuclideanSpace.single 0 (exampleCentre R k)) ?_)
    exact density_example_le hs hr hN1' hR rfl hrR' hrs hΓ hσ h0 h1
      (fun z n h ↦ hcu z r hr.le n h) (hmass k) hsq hηN hc.le hRr hupq

end FH
