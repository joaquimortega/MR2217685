/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Levi
public import FockHypersurfaces.Flat

/-!
# The area measure of a uniformly flat hypersurface

See `blueprint/M10_Area.md` (Propositions 3.2 (B) and 6.1, and inequality (8) of the paper).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- **Proposition 3.2 (B).** The area of `W ∩ B(z, R)` is bounded uniformly in `z`. -/
theorem area_ball_le (n : ℕ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ T : Cn n → ℂ, IsDefining T → IsUniformlyFlat ε T →
      ∀ z, area T (ball z R) ≤ C := by
  sorry

/-- Inequality (8) of the paper: the weighted sub-mean value inequality on `W`. -/
theorem trace_submean (n : ℕ) {ε M p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∃ C : ℝ≥0, ∀ T : Cn n → ℂ, IsDefining T → IsUniformlyFlat ε T →
      ∀ φ : Cn n → ℝ, ContDiff ℝ 2 φ → (∀ z v, levi φ z v ≤ M * ‖v‖ ^ 2) →
      ∀ f : Cn n → ℂ, IsHolomorphicOn T f → ∀ w ∈ zeroSet T,
        ENNReal.ofReal ((‖f w‖ * Real.exp (-φ w)) ^ p) ≤
          C * ∫⁻ z in ball w 1, ENNReal.ofReal ((‖f z‖ * Real.exp (-φ z)) ^ p) ∂area T := by
  sorry

/-- **Corollary 6.2.** The restriction to `W` is bounded from `BF^p_φ(ℂⁿ)` to `bf^p_φ(W)`. -/
theorem lintegral_area_le (n : ℕ) {ε M p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∃ C : ℝ≥0, ∀ T : Cn n → ℂ, IsDefining T → IsUniformlyFlat ε T →
      ∀ φ : Cn n → ℝ, ContDiff ℝ 2 φ → (∀ z v, levi φ z v ≤ M * ‖v‖ ^ 2) →
      ∀ F : Cn n → ℂ, Differentiable ℂ F →
        ∫⁻ z, ENNReal.ofReal ((‖F z‖ * Real.exp (-φ z)) ^ p) ∂area T ≤
          C * ∫⁻ z, ENNReal.ofReal ((‖F z‖ * Real.exp (-φ z)) ^ p) := by
  sorry

end FH
