/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Flat

/-!
# Division by the defining function

See `blueprint/M09_Division.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- A holomorphic function which vanishes on `W = {T = 0}` is a multiple of `T`. -/
theorem exists_eq_mul {T : Cn n → ℂ} (hT : IsDefining T) {U : Set (Cn n)} (hU : IsOpen U)
    {Q : Cn n → ℂ} (hQ : DifferentiableOn ℂ Q U) (h0 : ∀ z ∈ U, z ∈ zeroSet T → Q z = 0) :
    ∃ q : Cn n → ℂ, DifferentiableOn ℂ q U ∧ ∀ z ∈ U, Q z = T z * q z := by
  sorry

/-- `1 / |T|²` is not integrable near any point of `W` (Lemma 4.2 (c)): a function `u`
continuous at `w ∈ W` with `u / T` square integrable near `w` vanishes at `w`. -/
theorem eq_zero_of_integrableOn {T : Cn n → ℂ} (hT : IsDefining T) {w : Cn n}
    (hw : w ∈ zeroSet T) {u : Cn n → ℂ} (hu : ContinuousAt u w) {r : ℝ} (hr : 0 < r)
    (hint : IntegrableOn (fun z ↦ ‖u z / T z‖ ^ 2) (ball w r)) : u w = 0 := by
  sorry

end FH
