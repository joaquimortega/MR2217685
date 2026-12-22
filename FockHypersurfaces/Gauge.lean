/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Hormander

/-!
# Local holomorphic gauges for a weight with bounded Levi form

See `blueprint/M07_Gauge.md` (Lemma 5.2 of the paper and [Lin-01, Lemma 6]).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- A smooth function with bounded Levi form is, on each unit ball, at bounded distance from the
real part of an entire function. -/
theorem exists_gauge (n : ℕ) (M : ℝ) :
    ∃ C : ℝ, ∀ φ : Cn n → ℝ, ContDiff ℝ ∞ φ → (∀ z v, |levi φ z v| ≤ M * ‖v‖ ^ 2) → ∀ z₀,
      ∃ H : Cn n → ℂ, Differentiable ℂ H ∧ ∀ z ∈ ball z₀ 1, |φ z - (H z).re| ≤ C := by
  sorry

end FH
