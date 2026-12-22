/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Kernel
public import FockHypersurfaces.Division

/-!
# The mass of `√-1 ∂∂̄ log |T|` for a uniformly flat hypersurface, and the singularity

See `blueprint/M12_FlatMass.md` (Section 4 of the paper).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- The mass of the current of integration on `W` in a ball is bounded uniformly in the centre. -/
theorem leviMass_log_le_of_flat (n : ℕ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Cn n → ℂ, IsDefining T → IsUniformlyFlat ε T → ∀ z v,
      leviMass (fun x ↦ Real.log ‖T x‖) z r v ≤ ENNReal.ofReal (C * ‖v‖ ^ 2) := by
  sorry

/-- **Lemma 4.2 (a), (b).** The singularity `s = log |T| - (average of log |T|)` is `≤ 0`, and it is
bounded below at distance `≥ η` from `W`, uniformly. -/
theorem singularity_bounds (n : ℕ) {ε r₁ r₂ η : ℝ} (hε : 0 < ε) (h₁ : 0 < r₁) (h₂ : r₁ < r₂)
    (hη : 0 < η) {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) :
    ∃ C : ℝ, ∀ T : Cn n → ℂ, IsDefining T → IsUniformlyFlat ε T → ∀ z, z ∉ zeroSet T →
      Real.log ‖T z‖ * ∫ ζ, k ζ ≤ avg k (fun x ↦ Real.log ‖T x‖) z ∧
      ((∀ w ∈ zeroSet T, η ≤ dist z w) →
        avg k (fun x ↦ Real.log ‖T x‖) z ≤ Real.log ‖T z‖ * ∫ ζ, k ζ + C) := by
  sorry

end FH
