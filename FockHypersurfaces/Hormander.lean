/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.BasicEstimate

/-!
# Hörmander's theorem on `ℂⁿ` for smooth strictly plurisubharmonic weights

See `blueprint/M05_Hormander.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

open TauCeti

/-- **Hörmander's theorem** on `ℂⁿ`, for a smooth weight with `√-1 ∂∂̄φ ≥ c ω`. -/
theorem hormander {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : 0 < c)
    (hφc : ∀ z v, c * ‖v‖ ^ 2 ≤ levi φ z v) {g : Cn n → (Cn n →L⋆[ℂ] ℂ)} (hg : IsClosedForm g)
    (hint : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) :
    ∃ u : Cn n → ℂ, ContDiff ℝ ∞ u ∧ (∀ z, conjWirtingerDeriv u z = g z) ∧
      Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) ∧
      ∫ z, ‖u z‖ ^ 2 * Real.exp (-φ z) ≤ c⁻¹ * ∫ z, ‖g z‖ ^ 2 * Real.exp (-φ z) := by
  sorry

end FH
