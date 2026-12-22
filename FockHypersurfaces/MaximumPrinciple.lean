/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Interpolation

/-!
# The maximum principle and sampling in the uniform norm

See `blueprint/M17_MaximumPrinciple.md`. This replaces Lemmas 6.3–6.7 of the paper.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- The maximum principle: if `Q = T G` is bounded by `A e^φ` on `B(z₀, R)` and the averages of
`log |T|` dominate `φ`, then `Q` is small at `z₀` when `R` is large. -/
theorem norm_le_of_isDominating {c C ρ : ℝ} {T : Cn n → ℂ} {φ Λ : Cn n → ℝ}
    {μ : Measure (Cn n)} (h : IsDominating c C ρ T φ Λ μ) (hT : Differentiable ℂ T)
    {G : Cn n → ℂ} (hG : Differentiable ℂ G) {A R : ℝ} (hA : 0 < A) (hρ : 0 ≤ ρ) (hR : ρ < R)
    {z₀ : Cn n} (hQ : ∀ z ∈ closedBall z₀ R, ‖T z * G z‖ * Real.exp (-φ z) ≤ A) :
    ‖T z₀ * G z₀‖ * Real.exp (-φ z₀) ≤ A * Real.exp (C - c / 2 * (R - ρ) ^ 2) := by
  sorry

/-- Sampling in the uniform norm, with a constant depending only on the parameters. -/
theorem fockNorm_top_le (n : ℕ) {m M ε c C ρ : ℝ} (hε : 0 < ε) (hc : 0 < c) (hρ : 0 ≤ ρ) :
    ∃ K : ℝ≥0, ∀ (φ Λ : Cn n → ℝ) (T : Cn n → ℂ) (μ : Measure (Cn n)), IsWeight m M φ →
      IsDefining T → IsUniformlyFlat ε T → IsDominating c C ρ T φ Λ μ →
      ∀ F : Cn n → ℂ, MemFock φ ∞ F → fockNorm φ ∞ F ≤ K * traceNorm φ ∞ T F := by
  sorry

end FH
