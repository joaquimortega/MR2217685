/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# A Riemann sum for Cauchy's formula

Cauchy's formula on the circle of radius `2`, with the integral replaced by its Riemann sum with `N`
points, holds on the unit disc up to an error of order `1 / N`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

public section

namespace FH

/-- The `l`-th of `N` equally spaced points of the circle of radius `2`. -/
noncomputable def circleNode (N : ℕ) (l : ℕ) : ℂ :=
  circleMap 0 2 (2 * Real.pi * l / N)

/-- The nodes lie on the circle of radius `2`. -/
theorem norm_circleNode (N l : ℕ) : ‖circleNode N l‖ = 2 := by
  simp [circleNode]

/-- The Cauchy kernel `ξ / (ξ - w)` is bounded by `2` for `|w| ≤ 1` and `|ξ| = 2`. -/
theorem norm_inv_one_sub_div_le {w ξ : ℂ} (hw : ‖w‖ ≤ 1) (hξ : ‖ξ‖ = 2) :
    ‖(1 - w / ξ)⁻¹‖ ≤ 2 := by
  have h : ‖w / ξ‖ ≤ 1 / 2 := by
    rw [norm_div, hξ]
    linarith
  have h1 := norm_sub_norm_le (1 : ℂ) (w / ξ)
  rw [norm_one] at h1
  rw [norm_inv]
  exact inv_le_of_inv_le₀ two_pos (by linarith)

/-- A left Riemann sum of a Lipschitz function. -/
private lemma norm_integral_sub_sum_le {g : ℝ → ℂ} {L T : ℝ} (hT : 0 ≤ T)
    (hg : ∀ x y, ‖g x - g y‖ ≤ L * |x - y|) (hgc : Continuous g) {N : ℕ} (hN : N ≠ 0) :
    ‖(∫ x in (0 : ℝ)..T, g x) - ∑ l ∈ Finset.range N, (T / N : ℝ) • g (T * l / N)‖ ≤
      L * T ^ 2 / N := by
  have hL : 0 ≤ L := by
    have h := (norm_nonneg _).trans (hg 1 0)
    simpa using h
  have : (0 : ℝ) < N := by positivity
  set t : ℕ → ℝ := fun l ↦ T * l / N with ht
  have hstep (l : ℕ) : t (l + 1) - t l = T / N := by
    simp only [ht, Nat.cast_add, Nat.cast_one]
    ring
  have h0 : t 0 = 0 := by simp [ht]
  have h1 : t N = T := by
    simp only [ht]
    field_simp
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume) (a := t)
    (n := N) fun k _ ↦ hgc.intervalIntegrable _ _
  rw [h0, h1] at hsum
  rw [← hsum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ ↦ L * (T / N) * (T / N)) fun l _ ↦ ?_).trans_eq ?_
  · have hc : (T / N : ℝ) • g (t l) = ∫ _ in t l..t (l + 1), g (t l) := by
      rw [intervalIntegral.integral_const, hstep]
    change ‖(∫ x in t l..t (l + 1), g x) - (T / N : ℝ) • g (t l)‖ ≤ _
    rw [hc, ← intervalIntegral.integral_sub (hgc.intervalIntegrable _ _)
      intervalIntegrable_const]
    have hle : t l ≤ t (l + 1) := by
      have := hstep l
      have : 0 ≤ T / N := by positivity
      linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := L * (T / N)) fun x hx ↦ ?_).trans_eq ?_
    · rw [uIoc_of_le hle] at hx
      refine (hg _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
      rw [abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2, hstep l]
    · rw [hstep, abs_of_nonneg (by positivity)]
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp

/-- The integrand of Cauchy's formula is Lipschitz in the angle. -/
private lemma norm_cauchy_sub_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {S : ℝ}
    (hS : ∀ x, ‖x‖ ≤ 3 → ‖f x‖ ≤ S) {w : ℂ} (hw : ‖w‖ ≤ 1) (x y : ℝ) :
    ‖(1 - w / circleMap 0 2 x)⁻¹ * f (circleMap 0 2 x) -
      (1 - w / circleMap 0 2 y)⁻¹ * f (circleMap 0 2 y)‖ ≤ 6 * S * |x - y| := by
  have : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by simp))
  set ξ : ℝ → ℂ := circleMap 0 2 with hξ
  have hn (t : ℝ) : ‖ξ t‖ = 2 := by simp [hξ]
  have hne (t : ℝ) : ξ t - w ≠ 0 := fun h ↦ by
    rw [sub_eq_zero] at h
    have := hn t
    rw [h] at this
    linarith
  have hne0 (t : ℝ) : ξ t ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; norm_num)
  have heq (t : ℝ) : (1 - w / ξ t)⁻¹ * f (ξ t) = ξ t / (ξ t - w) * f (ξ t) := by
    rw [one_sub_div (hne0 t), inv_div]
  have hd (t : ℝ) : HasDerivAt (fun t ↦ ξ t / (ξ t - w) * f (ξ t))
      ((-w / (ξ t - w) ^ 2 * f (ξ t) + ξ t / (ξ t - w) * deriv f (ξ t)) *
        (circleMap 0 2 t * I)) t := by
    have h1 : HasDerivAt (fun z ↦ z / (z - w)) (-w / (ξ t - w) ^ 2) (ξ t) := by
      refine ((hasDerivAt_id (ξ t)).fun_div ((hasDerivAt_id (ξ t)).sub_const w)
        (hne t)).congr_deriv ?_
      simp
    exact (h1.fun_mul (hf (ξ t)).hasDerivAt).comp t (hasDerivAt_circleMap 0 2 t)
  have hbound (t : ℝ) : ‖(-w / (ξ t - w) ^ 2 * f (ξ t) + ξ t / (ξ t - w) * deriv f (ξ t)) *
      (circleMap 0 2 t * I)‖ ≤ 6 * S := by
    have h1 : 1 ≤ ‖ξ t - w‖ := by linarith [norm_sub_norm_le (ξ t) w, hn t]
    have h2 : ‖-w / (ξ t - w) ^ 2‖ ≤ 1 := by
      rw [norm_div, norm_neg, norm_pow]
      exact div_le_one_of_le₀ (hw.trans (one_le_pow₀ h1)) (by positivity)
    have h3 : ‖ξ t / (ξ t - w)‖ ≤ 2 := by
      rw [norm_div, hn, div_le_iff₀ (one_pos.trans_le h1)]
      linarith
    have h4 : ‖deriv f (ξ t)‖ ≤ S := by
      refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hf.diffContOnCl
        fun z hz ↦ hS z ?_).trans_eq (div_one S)
      rw [mem_sphere_iff_norm] at hz
      linarith [norm_le_norm_add_norm_sub' z (ξ t), hn t]
    have h5 : ‖f (ξ t)‖ ≤ S := hS _ (by rw [hn]; norm_num)
    rw [norm_mul, norm_mul, norm_I, mul_one, ← hξ, hn]
    have h6 := (norm_add_le (-w / (ξ t - w) ^ 2 * f (ξ t))
      (ξ t / (ξ t - w) * deriv f (ξ t))).trans
      (add_le_add (norm_mul_le_of_le h2 h5) (norm_mul_le_of_le h3 h4))
    linarith
  rw [heq, heq]
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
    (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t _ ↦ hbound t) convex_univ (mem_univ y) (mem_univ x)
  rwa [Real.norm_eq_abs] at this

/-- Cauchy's formula on the circle of radius `2`, replaced by its Riemann sum with `N` points. -/
theorem norm_sub_sum_circleNode_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {S : ℝ}
    (hS : ∀ x, ‖x‖ ≤ 3 → ‖f x‖ ≤ S) {w : ℂ} (hw : ‖w‖ ≤ 1) {N : ℕ} (hN : N ≠ 0) :
    ‖f w - ∑ l ∈ Finset.range N, (N : ℂ)⁻¹ * (1 - w / circleNode N l)⁻¹ * f (circleNode N l)‖ ≤
      12 * Real.pi * S / N := by
  set g : ℝ → ℂ := fun t ↦ (1 - w / circleMap 0 2 t)⁻¹ * f (circleMap 0 2 t) with hg
  have : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by simp))
  have hlip := norm_cauchy_sub_le hf hS hw
  have hgc : Continuous g :=
    (LipschitzWith.of_dist_le' (K := 6 * S) fun x y ↦ by
      rw [dist_eq_norm, Real.dist_eq]
      exact hlip x y).continuous
  have hcauchy : ∫ t in (0 : ℝ)..2 * Real.pi, g t = (2 * Real.pi : ℂ) * f w := by
    have hw2 : w ∈ ball (0 : ℂ) 2 := by
      rw [mem_ball_zero_iff]
      linarith
    have h := (hf.diffContOnCl (s := ball (0 : ℂ) 2)).circleIntegral_sub_inv_smul hw2
    have he : (∮ z in C((0 : ℂ), 2), (z - w)⁻¹ • f z) =
        I * ∫ t in (0 : ℝ)..2 * Real.pi, g t := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have h0 : circleMap 0 2 t ≠ 0 := circleMap_ne_center two_ne_zero
      simp only [deriv_circleMap, smul_eq_mul, hg]
      rw [one_sub_div h0, inv_div]
      ring
    rw [he, smul_eq_mul] at h
    exact mul_left_cancel₀ I_ne_zero (h.trans (by ring))
  have key := norm_integral_sub_sum_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hlip hgc hN
  have hsum : ∑ l ∈ Finset.range N, (2 * Real.pi / N : ℝ) • g (2 * Real.pi * l / N) =
      (2 * Real.pi : ℂ) * ∑ l ∈ Finset.range N,
        (N : ℂ)⁻¹ * (1 - w / circleNode N l)⁻¹ * f (circleNode N l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [hg, circleNode, Complex.real_smul]
    push_cast
    ring
  rw [hcauchy, hsum, ← mul_sub, norm_mul] at key
  have h2 : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2] at key
  refine le_of_mul_le_mul_left (key.trans_eq ?_) (by positivity : (0 : ℝ) < 2 * Real.pi)
  ring

end FH
