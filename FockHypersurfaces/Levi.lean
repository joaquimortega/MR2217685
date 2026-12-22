/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Defs
public import TauCeti.Analysis.Complex.LeviForm.Basic

/-!
# Calculus of the Levi form and sub-mean value inequalities

See `blueprint/M01_Levi.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- The Levi form of `Defs` is the diagonal of the Levi form of Tau Ceti. -/
theorem levi_eq_re_leviForm (u : Cn n → ℝ) (z v : Cn n) :
    levi u z v = (TauCeti.leviForm u z v v).re := by
  sorry

theorem levi_add {u w : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z) (hw : ContDiffAt ℝ 2 w z)
    (v : Cn n) : levi (fun x ↦ u x + w x) z v = levi u z v + levi w z v := by
  sorry

theorem levi_const_mul (a : ℝ) {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z) (v : Cn n) :
    levi (fun x ↦ a * u x) z v = a * levi u z v := by
  sorry

theorem levi_smul {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z) (c : ℂ) (v : Cn n) :
    levi u z (c • v) = ‖c‖ ^ 2 * levi u z v := by
  sorry

theorem levi_norm_sub_sq (a z v : Cn n) : levi (fun x ↦ ‖x - a‖ ^ 2) z v = ‖v‖ ^ 2 := by
  sorry

theorem levi_comp_analyticAt {k : ℕ} {u : Cn n → ℝ} {h : Cn k → Cn n} {x : Cn k}
    (hu : ContDiffAt ℝ 2 u (h x)) (hh : AnalyticAt ℂ h x) (v : Cn k) :
    levi (fun y ↦ u (h y)) x v = levi u (h x) (fderiv ℂ h x v) := by
  sorry

theorem levi_re_eq_zero {H : Cn n → ℂ} {z : Cn n} (hH : AnalyticAt ℂ H z) (v : Cn n) :
    levi (fun x ↦ (H x).re) z v = 0 := by
  sorry

theorem levi_log_norm_eq_zero {F : Cn n → ℂ} {z : Cn n} (hF : AnalyticAt ℂ F z) (h0 : F z ≠ 0)
    (v : Cn n) : levi (fun x ↦ Real.log ‖F x‖) z v = 0 := by
  sorry

/-- The smooth regularisations `½ log (|F|² + δ²)` of `log |F|` are plurisubharmonic. -/
theorem levi_half_log_nonneg {F : Cn n → ℂ} {z : Cn n} (hF : AnalyticAt ℂ F z) {δ : ℝ}
    (hδ : 0 < δ) (v : Cn n) : 0 ≤ levi (fun x ↦ Real.log (‖F x‖ ^ 2 + δ ^ 2) / 2) z v := by
  sorry

theorem levi_exp_nonneg {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z) {v : Cn n}
    (h : 0 ≤ levi u z v) : 0 ≤ levi (fun x ↦ Real.exp (u x)) z v := by
  sorry

/-- At a local maximum the Levi form is `≤ 0`. -/
theorem levi_nonpos_of_isLocalMax {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z)
    (h : IsLocalMax u z) (v : Cn n) : levi u z v ≤ 0 := by
  sorry

/-- Integration by parts for the operator `∂ᵥ∂̄ᵥ`. -/
theorem integral_mul_levi {U : Set (Cn n)} (hU : IsOpen U) {u χ : Cn n → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hχ : IsTest U χ) (v : Cn n) :
    ∫ z, u z * levi χ z v = ∫ z, levi u z v * χ z := by
  sorry

/-- Sub-mean value inequality on the circle `z + e^{iθ} v`. -/
theorem le_circle_integral {U : Set (Cn n)} (hU : IsOpen U) {u : Cn n → ℝ}
    (hu : ContDiffOn ℝ 2 u U) {z v : Cn n} (hz : ∀ t : ℂ, ‖t‖ ≤ 1 → z + t • v ∈ U)
    (h : ∀ t : ℂ, ‖t‖ ≤ 1 → 0 ≤ levi u (z + t • v) v) :
    u z ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, u (z + cexp (θ * I) • v) := by
  sorry

/-- `k` is a circled averaging kernel in the ball of radius `R`: continuous, nonnegative, with
compact support in `B(0, R)`, and invariant under `ζ ↦ e^{iθ} ζ`. -/
structure IsCircledKernel (R : ℝ) (k : Cn n → ℝ) : Prop where
  continuous : Continuous k
  nonneg : ∀ ζ, 0 ≤ k ζ
  hasCompactSupport : HasCompactSupport k
  tsupport_subset : tsupport k ⊆ ball 0 R
  circled : ∀ c : ℂ, ‖c‖ = 1 → ∀ ζ, k (c • ζ) = k ζ

/-- A smooth circled cut-off function: `k = 1` on `B(0, r₁)`, `0 ≤ k ≤ 1`, supported in
`B(0, r₂)`. -/
structure IsCutoff (r₁ r₂ : ℝ) (k : Cn n → ℝ) : Prop where
  isTest : IsTest (ball 0 r₂) k
  mem_Icc : ∀ ζ, k ζ ∈ Icc (0 : ℝ) 1
  eq_one : ∀ ζ ∈ closedBall (0 : Cn n) r₁, k ζ = 1
  circled : ∀ c : ℂ, ‖c‖ = 1 → ∀ ζ, k (c • ζ) = k ζ

theorem exists_isCutoff (n : ℕ) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂) :
    ∃ k : Cn n → ℝ, IsCutoff r₁ r₂ k := by
  sorry

theorem IsCutoff.isCircledKernel {r₁ r₂ : ℝ} {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) :
    IsCircledKernel r₂ k := by
  sorry

theorem IsCutoff.integral_pos {r₁ r₂ : ℝ} (h₁ : 0 < r₁) {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) :
    0 < ∫ ζ, k ζ := by
  sorry

/-- Sub-mean value inequality for circled averages of plurisubharmonic functions. -/
theorem mul_integral_le_of_levi_nonneg {R : ℝ} {k : Cn n → ℝ} (hk : IsCircledKernel R k)
    {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffOn ℝ 2 u (ball z R))
    (h : ∀ x ∈ ball z R, ∀ v, 0 ≤ levi u x v) :
    u z * ∫ ζ, k ζ ≤ ∫ ζ, k ζ * u (z + ζ) := by
  sorry

/-- Weighted sub-mean value inequality: `|F|^p e^{-pφ}` is, up to a constant depending only on the
upper bound of the Levi form of `φ`, smaller at `z` than on average. -/
theorem weighted_submean {R M p : ℝ} (hM : 0 ≤ M) (hp : 0 < p) {k : Cn n → ℝ}
    (hk : IsCircledKernel R k) {F : Cn n → ℂ} {φ : Cn n → ℝ} {z : Cn n}
    (hF : DifferentiableOn ℂ F (ball z R)) (hφ : ContDiffOn ℝ 2 φ (ball z R))
    (hφM : ∀ x ∈ ball z R, ∀ v, levi φ x v ≤ M * ‖v‖ ^ 2) :
    (‖F z‖ * Real.exp (-φ z)) ^ p * ∫ ζ, k ζ ≤
      Real.exp (p * M * R ^ 2) *
        ∫ ζ, k ζ * (‖F (z + ζ)‖ * Real.exp (-φ (z + ζ))) ^ p := by
  sorry

/-- Weighted maximum principle on the circle `z + e^{iθ} v`. -/
theorem weighted_le_of_circle {U : Set (Cn n)} (hU : IsOpen U) {M : ℝ} {F : Cn n → ℂ}
    {φ : Cn n → ℝ} {z v : Cn n} (hz : ∀ t : ℂ, ‖t‖ ≤ 1 → z + t • v ∈ U)
    (hF : DifferentiableOn ℂ F U) (hφ : ContDiffOn ℝ 2 φ U)
    (hφM : ∀ x ∈ U, ∀ v, levi φ x v ≤ M * ‖v‖ ^ 2) {B : ℝ}
    (hB : ∀ t : ℂ, ‖t‖ = 1 → ‖F (z + t • v)‖ * Real.exp (-φ (z + t • v)) ≤ B) :
    ‖F z‖ * Real.exp (-φ z) ≤ Real.exp (M * ‖v‖ ^ 2) * B := by
  sorry

end FH
