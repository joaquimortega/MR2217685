/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Hormander

/-!
# Exponentially localised estimates for the canonical solution of `∂̄u = g`

See `blueprint/M06_Twisted.md`. This replaces the theorem of Berndtsson quoted in Section 5 of the
paper, and it covers all exponents `p`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

open TauCeti

/-- The canonical solution of `∂̄u = g` in `L²(e^{-φ})` satisfies estimates localised around every
point `z₀`, with constants depending only on the lower bound of the Levi form of `φ`. -/
theorem exists_localized_solution (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ φ : Cn n → ℝ, ContDiff ℝ ∞ φ →
      (∀ z v, c * ‖v‖ ^ 2 ≤ levi φ z v) → ∀ g : Cn n → (Cn n →L⋆[ℂ] ℂ), IsClosedForm g →
      Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) →
      ∃ u : Cn n → ℂ, ContDiff ℝ ∞ u ∧ (∀ z, conjWirtingerDeriv u z = g z) ∧
        Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) ∧
        ∀ z₀, ∫ z, ‖u z‖ ^ 2 * Real.exp (-φ z) * Real.exp (-κ * √(1 + ‖z - z₀‖ ^ 2)) ≤
          C * ∫ z, ‖g z‖ ^ 2 * Real.exp (-φ z) * Real.exp (-κ * √(1 + ‖z - z₀‖ ^ 2)) := by
  sorry

end FH
