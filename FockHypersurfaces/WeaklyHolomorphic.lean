/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Defs
public import TauCeti.Analysis.Complex.Wirtinger.WholeSpace

/-!
# Weakly holomorphic functions on `ℂⁿ`

See `blueprint/M03_WeaklyHolomorphic.md`. The operator `∂̄` is `TauCeti.conjWirtingerDeriv`; a
`(0,1)`-form is a function `Cn n → (Cn n →L⋆[ℂ] ℂ)`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

open TauCeti

/-- Integration by parts for `∂̄`. -/
theorem integral_mul_conjWirtingerDeriv {u χ : Cn n → ℂ} (hu : ContDiff ℝ 1 u)
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (v : Cn n) :
    ∫ z, u z * conjWirtingerDeriv χ z v = -∫ z, conjWirtingerDeriv u z v * χ z := by
  sorry

/-- Weyl's lemma: a locally integrable function with `∂̄u = 0` in the sense of distributions is
almost everywhere equal to an entire function. -/
theorem exists_differentiable_ae_eq {u : Cn n → ℂ} (hu : LocallyIntegrable u)
    (h : ∀ χ : Cn n → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ v,
      ∫ z, u z * conjWirtingerDeriv χ z v = 0) :
    ∃ H : Cn n → ℂ, Differentiable ℂ H ∧ u =ᵐ[volume] H := by
  sorry

/-- A `(0,1)`-form with smooth coefficients which is `∂̄`-closed. -/
structure IsClosedForm (g : Cn n → (Cn n →L⋆[ℂ] ℂ)) : Prop where
  contDiff : ContDiff ℝ ∞ g
  closed : ∀ z v w,
    conjWirtingerDeriv (fun y ↦ g y w) z v = conjWirtingerDeriv (fun y ↦ g y v) z w

end FH
