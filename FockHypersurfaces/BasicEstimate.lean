/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Levi
public import FockHypersurfaces.WeaklyHolomorphic
import TauCeti.Analysis.Calculus.FDeriv.OfReal

/-!
# The basic `L²` estimate for `∂̄` on test forms

See `blueprint/M04_BasicEstimate.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

open TauCeti

/-- For a `C²` real function `f`, the mixed second
Wirtinger derivative `\bar∂_v ∂_w f` is the Levi form `leviForm f x v w`.
Copied from `TauCeti.Analysis.Complex.Wirtinger.LeviForm` (The Tau Ceti contributors, Apache 2.0),
a module which is not part of the prebuilt packages. -/
theorem conjWirtingerDeriv_wirtingerDeriv_eq_leviForm {f : Cn n → ℝ} {x : Cn n}
    (hf : ContDiffAt ℝ 2 f x) (v w : Cn n) :
    conjWirtingerDeriv (fun y ↦ wirtingerDeriv (fun z ↦ (f z : ℂ)) y w) x v =
      leviForm f x v w := by
  have hD := hf.hasFDerivAt_fderiv_ofReal_comp_apply
  have hd : HasFDerivAt (fun y ↦ wirtingerDeriv (fun z ↦ (f z : ℂ)) y w) _ x :=
    (((hD w).sub ((hD (I • w)).const_smul I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
      (.of_forall fun y ↦ wirtingerDeriv_apply _ y w)
  rw [conjWirtingerDeriv_apply, hd.fderiv]
  apply Complex.ext <;> simp <;> ring

/-- The formal adjoint `δα = -∑ⱼ (∂ⱼαⱼ - (∂ⱼφ) αⱼ)` of `∂̄` in `L²(e^{-φ})`. -/
def dbarAdj (φ : Cn n → ℝ) (α : Fin n → Cn n → ℂ) (z : Cn n) : ℂ :=
  -∑ j, (wirtingerDeriv (α j) z (EuclideanSpace.single j 1) -
    wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) * α j z)

theorem integral_dbarAdj {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ) {α : Fin n → Cn n → ℂ}
    (hα : ∀ j, ContDiff ℝ ∞ (α j)) (hαc : ∀ j, HasCompactSupport (α j)) {u : Cn n → ℂ}
    (hu : ContDiff ℝ ∞ u) :
    ∫ z, u z * conj (dbarAdj φ α z) * Real.exp (-φ z) =
      ∫ z, (∑ j, conjWirtingerDeriv u z (EuclideanSpace.single j 1) * conj (α j z)) *
        Real.exp (-φ z) := by
  sorry

/-- The basic estimate of Morrey, Kohn and Hörmander for test forms. -/
theorem basic_estimate {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ) {c : ℝ}
    (hc : ∀ z v, c * ‖v‖ ^ 2 ≤ levi φ z v) {α : Fin n → Cn n → ℂ}
    (hα : ∀ j, ContDiff ℝ ∞ (α j)) (hαc : ∀ j, HasCompactSupport (α j)) :
    c * ∫ z, (∑ j, ‖α j z‖ ^ 2) * Real.exp (-φ z) ≤
      (∫ z, ‖dbarAdj φ α z‖ ^ 2 * Real.exp (-φ z)) +
        (∫ z, (∑ i, ∑ j, ‖conjWirtingerDeriv (α j) z (EuclideanSpace.single i 1) -
          conjWirtingerDeriv (α i) z (EuclideanSpace.single j 1)‖ ^ 2) * Real.exp (-φ z)) / 2 := by
  sorry

end FH
