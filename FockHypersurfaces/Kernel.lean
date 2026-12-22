/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.LogNorm

/-!
# Averages of weights, and the mass of `√-1 ∂∂̄u`

See `blueprint/M11_Kernel.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- The average `z ↦ ∫ k(ζ) u(z + ζ) dζ`. -/
def avg (k u : Cn n → ℝ) (z : Cn n) : ℝ :=
  ∫ ζ, k ζ * u (z + ζ)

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

theorem contDiff_avg {k u : Cn n → ℝ} (hk : IsTest univ k) (hu : LocallyIntegrable u) :
    ContDiff ℝ ∞ (avg k u) := by
  sorry

theorem levi_avg {k u : Cn n → ℝ} (hk : IsTest univ k) (hu : LocallyIntegrable u) (z v : Cn n) :
    levi (avg k u) z v = ∫ x, u x * levi (fun y ↦ k (y - z)) x v := by
  sorry

/-- The bounds of the Levi form of an averaged weight. -/
theorem IsWeight.levi_avg_mem {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {k : Cn n → ℝ}
    (hk : IsTest univ k) (hk0 : ∀ ζ, 0 ≤ k ζ) (z v : Cn n) :
    levi (avg k φ) z v ∈ Icc (m * ‖v‖ ^ 2 * ∫ ζ, k ζ) (M * ‖v‖ ^ 2 * ∫ ζ, k ζ) := by
  sorry

/-- Averaging changes a weight by a bounded amount. -/
theorem IsWeight.abs_avg_sub_le {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {r₁ r₂ : ℝ}
    {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) (z : Cn n) :
    |avg k φ z - φ z * ∫ ζ, k ζ| ≤ M * r₂ ^ 2 * ∫ ζ, k ζ := by
  sorry

theorem IsWeight.leviMass_mem {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) (z v : Cn n)
    (r : ℝ) : leviMass φ z r v ∈
      Icc (ENNReal.ofReal (m * ‖v‖ ^ 2) * volume (ball z r))
        (ENNReal.ofReal (M * ‖v‖ ^ 2) * volume (ball z r)) := by
  sorry

theorem ofReal_levi_avg_log_le {T : Cn n → ℂ} (hT : Differentiable ℂ T) (h0 : ∃ z, T z ≠ 0)
    {r₁ r₂ : ℝ} {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) (z v : Cn n) :
    ENNReal.ofReal (levi (avg k fun x ↦ Real.log ‖T x‖) z v) ≤
      leviMass (fun x ↦ Real.log ‖T x‖) z r₂ v := by
  sorry

theorem leviMass_log_le {T : Cn n → ℂ} (hT : Differentiable ℂ T) (h0 : ∃ z, T z ≠ 0)
    {r₁ r₂ : ℝ} {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) (z v : Cn n) :
    leviMass (fun x ↦ Real.log ‖T x‖) z r₁ v ≤
      ENNReal.ofReal (levi (avg k fun x ↦ Real.log ‖T x‖) z v) := by
  sorry

theorem IsWeight.levi_avg_le_add {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {r₁ r₂ : ℝ}
    (h₁ : 0 < r₁) (h₂ : r₁ < r₂) {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) (z v : Cn n) :
    levi (avg k φ) z v ≤ (leviMass φ z r₁ v).toReal +
      M * ‖v‖ ^ 2 * (volume.real (ball (0 : Cn n) r₂) - volume.real (ball (0 : Cn n) r₁)) := by
  sorry

/-- For a weight, the mass in a ball and the averaged Levi form differ by the volume of a thin
shell. -/
theorem IsWeight.leviMass_le_add {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {r₁ r₂ : ℝ}
    (h₁ : 0 < r₁) (h₂ : r₁ < r₂) {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) (z v : Cn n) :
    leviMass φ z r₂ v ≤ ENNReal.ofReal (levi (avg k φ) z v +
      M * ‖v‖ ^ 2 * (volume.real (ball (0 : Cn n) r₂) - volume.real (ball (0 : Cn n) r₁))) := by
  sorry

end FH
