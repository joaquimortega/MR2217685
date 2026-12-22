/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Levi

/-!
# The plurisubharmonic function `log |F|`

See `blueprint/M02_LogNorm.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

variable {F : Cn n → ℂ}

theorem locallyIntegrable_log_norm (hF : Differentiable ℂ F) (h0 : ∃ z, F z ≠ 0) :
    LocallyIntegrable (fun z ↦ Real.log ‖F z‖) := by
  sorry

theorem volume_zeroSet (hF : Differentiable ℂ F) (h0 : ∃ z, F z ≠ 0) :
    volume (zeroSet F) = 0 := by
  sorry

/-- `√-1 ∂∂̄ log |F| ≥ 0` in the sense of currents. -/
theorem integral_log_norm_mul_levi_nonneg (hF : Differentiable ℂ F) (h0 : ∃ z, F z ≠ 0)
    {χ : Cn n → ℝ} (hχ : IsTest univ χ) (hχ0 : ∀ z, 0 ≤ χ z) (v : Cn n) :
    0 ≤ ∫ z, Real.log ‖F z‖ * levi χ z v := by
  sorry

/-- `log |F|` is pluriharmonic where `F ≠ 0`. -/
theorem integral_log_norm_mul_levi_eq_zero {U : Set (Cn n)} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (h0 : ∀ z ∈ U, F z ≠ 0) {χ : Cn n → ℝ} (hχ : IsTest U χ)
    (v : Cn n) : ∫ z, Real.log ‖F z‖ * levi χ z v = 0 := by
  sorry

theorem log_norm_mul_integral_le (hF : Differentiable ℂ F) {z : Cn n} (hz : F z ≠ 0) {R : ℝ}
    {k : Cn n → ℝ} (hk : IsCircledKernel R k) :
    Real.log ‖F z‖ * ∫ ζ, k ζ ≤ ∫ ζ, k ζ * Real.log ‖F (z + ζ)‖ := by
  sorry

end FH
