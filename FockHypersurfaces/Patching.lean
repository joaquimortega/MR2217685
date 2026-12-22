/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.LocalExtension
public import FockHypersurfaces.RegularPair
public import FockHypersurfaces.WeaklyHolomorphic

/-!
# Smooth extension with `∂̄F` divisible by `T`

See `blueprint/M15_Patching.md` (Section 5.3 and Lemma 5.3 of the paper).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

open TauCeti

/-- The local extensions are patched to a smooth extension `F` of `f` with `∂̄F = T g`, where the
`∂̄`-closed form `g` is bounded with respect to the weight `φ - L`. -/
theorem exists_patching (n : ℕ) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ η > 0, ∀ c C₀ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Cn n → ℂ) (φ L : Cn n → ℝ), IsDefining T →
      IsUniformlyFlat ε T → IsRegularPair c M C₀ η T φ L →
      ∀ f : Cn n → ℂ, IsHolomorphicOn T f → ∀ B : Cn n → ℝ, (∀ z, 0 ≤ B z) →
        (∀ z, ∀ w ∈ zeroSet T ∩ ball z 2, ‖f w‖ * Real.exp (-φ w) ≤ B z) →
        ∃ (F : Cn n → ℂ) (g : Cn n → (Cn n →L⋆[ℂ] ℂ)), ContDiff ℝ ∞ F ∧ IsClosedForm g ∧
          (∀ z ∈ zeroSet T, F z = f z) ∧ (∀ z, conjWirtingerDeriv F z = T z • g z) ∧
          (∀ z, ‖F z‖ * Real.exp (-φ z) ≤ C * B z) ∧
          ∀ z, ‖g z‖ * Real.exp (L z - φ z) ≤ C * B z := by
  sorry

end FH
