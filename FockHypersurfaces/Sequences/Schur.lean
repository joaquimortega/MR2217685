/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Lines

/-!
# The Schur complement of the Levi matrix of a weight on `ℂ²`

See `blueprint/M20_Sequences.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

private theorem levi_eq_quadratic (φ : Cn 2 → ℝ) (x : Cn 2) (v : Cn 2)
    (hs : ∀ v w, fderiv ℝ (fderiv ℝ φ) x v w = fderiv ℝ (fderiv ℝ φ) x w v) :
    levi φ x v = (∑ i, ∑ j, leviMatrix φ x i j * v i * (starRingEnd ℂ) (v j)).re := by
  have hv : v = (v 0).re • EuclideanSpace.single 0 1 + (v 0).im • (I • EuclideanSpace.single 0 1)
      + (v 1).re • EuclideanSpace.single 1 1 + (v 1).im • (I • EuclideanSpace.single 1 1) := by
    ext i; fin_cases i <;> simp
  have hIv : I • v = (-(v 0).im) • EuclideanSpace.single 0 1
      + (v 0).re • (I • EuclideanSpace.single 0 1)
      + (-(v 1).im) • EuclideanSpace.single 1 1 + (v 1).re • (I • EuclideanSpace.single 1 1) := by
    ext i
    fin_cases i
    all_goals refine Complex.ext ?_ ?_
    all_goals simp
  set D := fderiv ℝ (fderiv ℝ φ) x
  set a := (v 0).re; set b := (v 0).im; set c := (v 1).re; set d := (v 1).im
  have h0 : v 0 = a + b * I := by simp [a, b]
  have h1 : v 1 = c + d * I := by simp [c, d]
  simp only [levi, leviMatrix, Fin.sum_univ_two, h0, h1]
  rw [show fderiv ℝ (fderiv ℝ φ) x = D from rfl, hIv]
  nth_rewrite 1 2 [hv]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, hs (I • EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1),
    hs (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1),
    hs (EuclideanSpace.single 1 1) (I • EuclideanSpace.single 0 1),
    hs (I • EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1),
    hs (I • EuclideanSpace.single 1 1) (I • EuclideanSpace.single 0 1),
    hs (I • EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- The Schur complement inequality: the Levi form of a weight on `ℂ²` in the direction `v` is at
least `det H / H₁₁ · |v₀|²`, the minimum is attained, and `det H / H₁₁ ≥ m`. -/
theorem levi_schur {m M : ℝ} {φ : Cn 2 → ℝ} (hφ : IsWeight m M φ) (hφ2 : ContDiff ℝ 2 φ)
    (x : Cn 2) :
    (leviMatrix φ x 1 1).re ∈ Icc m M ∧
      m ≤ (leviMatrix φ x).det.re / (leviMatrix φ x 1 1).re ∧
      (∀ v : Cn 2, (leviMatrix φ x).det.re / (leviMatrix φ x 1 1).re * ‖v 0‖ ^ 2 ≤ levi φ x v) ∧
      ∃ w : Cn 2, w 0 = 1 ∧ ‖w‖ ^ 2 ≤ 1 + (M / m) ^ 2 ∧
        levi φ x w = (leviMatrix φ x).det.re / (leviMatrix φ x 1 1).re := by
  have hb := ((isWeight_iff_of_contDiff hφ2).1 hφ).2 x
  have hm := hφ.pos
  have hs (v w : Cn 2) : fderiv ℝ (fderiv ℝ φ) x v w = fderiv ℝ (fderiv ℝ φ) x w v :=
    (hφ2.contDiffAt.isSymmSndFDerivAt (by simp)) v w
  set H := leviMatrix φ x with hH
  have hdiag (i : Fin 2) : levi φ x (EuclideanSpace.single i 1) = (H i i).re := by
    simp [levi, hH, leviMatrix]
  have hbd (i : Fin 2) : (H i i).re ∈ Icc m M := by
    rw [← hdiag]
    simpa using hb (EuclideanSpace.single i 1)
  have h01 : H 0 1 = (starRingEnd ℂ) (H 1 0) := by
    simp only [hH, leviMatrix, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_ofNat, hs (EuclideanSpace.single 0 1), hs (I • EuclideanSpace.single 0 1)]
    push_cast; ring
  have him (i : Fin 2) : (H i i).im = 0 := by
    have h : (starRingEnd ℂ) (H i i) = H i i := by
      simp only [hH, leviMatrix, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_ofNat, hs (I • EuclideanSpace.single i 1) (EuclideanSpace.single i 1)]
      push_cast; ring
    exact Complex.conj_eq_iff_im.1 h
  set p := (H 0 0).re with hp
  set q := (H 1 1).re with hq
  set z := H 1 0 with hz
  have hq0 : 0 < q := hm.trans_le (hbd 1).1
  have h00 : H 0 0 = p := Complex.ext (by simp [hp]) (by simp [him 0])
  have h11 : H 1 1 = q := Complex.ext (by simp [hq]) (by simp [him 1])
  have hdet : H.det.re = p * q - ‖z‖ ^ 2 := by
    rw [Matrix.det_fin_two, h00, h11, h01, ← hz, Complex.conj_mul']
    norm_cast
  set S := H.det.re / q with hS
  have hform (v : Cn 2) :
      levi φ x v = S * ‖v 0‖ ^ 2 + ‖(starRingEnd ℂ) z * v 0 + q * v 1‖ ^ 2 / q := by
    rw [levi_eq_quadratic φ x v hs, ← hH, hS, hdet]
    simp only [Fin.sum_univ_two, h00, h11, h01, ← hz]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, mul_re, add_im,
      mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
    field_simp
    ring
  set w : Cn 2 := !₂[1, -(starRingEnd ℂ) z / q] with hw
  have hw0 : w 0 = 1 := by simp [hw]
  have hw1 : w 1 = -(starRingEnd ℂ) z / q := by simp [hw]
  have hlw : levi φ x w = S := by
    have h : (starRingEnd ℂ) z * w 0 + q * w 1 = 0 := by
      rw [hw0, hw1]
      have : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
      field_simp
      ring
    rw [hform, h, hw0]
    simp
  have hnw : ‖w‖ ^ 2 = 1 + ‖z‖ ^ 2 / q ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hw0, hw1]
    simp [div_pow, abs_of_pos hq0]
  have hmS : m ≤ S := by
    have h1 := (hb w).1
    rw [hlw, hnw] at h1
    refine le_trans ?_ h1
    exact le_mul_of_one_le_right hm.le (le_add_of_nonneg_right (by positivity))
  refine ⟨hbd 1, hmS, fun v ↦ ?_, w, hw0, ?_, hlw⟩
  · rw [hform]
    exact le_add_of_nonneg_right (by positivity)
  · have hzq : ‖z‖ / q ≤ M / m := by
      have h1 : ‖z‖ ^ 2 ≤ p * q := by
        have : 0 < S := hm.trans_le hmS
        rw [hS, hdet, div_pos_iff_of_pos_right hq0] at this
        linarith
      have h2 : ‖z‖ ≤ M := by
        have hM : 0 ≤ M := hm.le.trans ((hbd 1).1.trans (hbd 1).2)
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) hM two_ne_zero).1 (h1.trans ?_)
        rw [sq]
        exact mul_le_mul (hbd 0).2 (hbd 1).2 hq0.le hM
      exact div_le_div₀ ((norm_nonneg _).trans h2) h2 hm (hbd 1).1
    rw [hnw, ← div_pow]
    exact add_le_add le_rfl (pow_le_pow_left₀ (by positivity) hzq 2)

end FH
