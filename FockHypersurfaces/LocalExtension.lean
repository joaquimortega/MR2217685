/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Gauge
public import FockHypersurfaces.Flat

/-!
# Local extension from the hypersurface

See `blueprint/M14_LocalExtension.md` (Proposition 5.1 of the paper).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- **Proposition 5.1**, with supremum norms: a holomorphic function on `W` extends to balls of a
fixed radius `ρ` centred on `W`, with uniform weighted bounds. -/
theorem exists_local_extension (n : ℕ) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ ε / 16 ∧ 0 ≤ C ∧ ∀ (T : Cn n → ℂ) (φ : Cn n → ℝ),
      IsDefining T → IsUniformlyFlat ε T → ContDiff ℝ ∞ φ →
      (∀ z v, |levi φ z v| ≤ M * ‖v‖ ^ 2) → ∀ f : Cn n → ℂ, IsHolomorphicOn T f →
      ∀ w ∈ zeroSet T, ∀ B : ℝ,
        (∀ w' ∈ zeroSet T ∩ ball w 1, ‖f w'‖ * Real.exp (-φ w') ≤ B) →
        ∃ F : Cn n → ℂ, DifferentiableOn ℂ F (ball w ρ) ∧
          (∀ z ∈ zeroSet T ∩ ball w ρ, F z = f z) ∧
          ∀ z ∈ ball w ρ, ‖F z‖ * Real.exp (-φ z) ≤ C * B := by
  sorry

end FH
