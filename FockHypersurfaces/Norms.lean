/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Kernel

/-!
# Comparison of norms and of weights

Auxiliary facts shared by the modules on interpolation and sampling. See `blueprint/M10b_Norms.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ} {T f : Cn n → ℂ} {φ ψ : Cn n → ℝ}

theorem IsDefining.isClosed_zeroSet (hT : IsDefining T) : IsClosed (zeroSet T) :=
  isClosed_eq hT.differentiable.continuous continuous_const

/-- A holomorphic function on `W` is continuous on `W`. -/
theorem IsHolomorphicOn.continuousOn (hf : IsHolomorphicOn T f) : ContinuousOn f (zeroSet T) := by
  intro w hw
  obtain ⟨F, hF, he⟩ := hf w hw
  refine (hF.continuousAt.continuousWithinAt (s := zeroSet T)).congr_of_eventuallyEq ?_
    (he.self_of_nhds hw).symm
  filter_upwards [mem_nhdsWithin_of_mem_nhds he, self_mem_nhdsWithin] with z h1 h2
  exact (h1 h2).symm

/-- The weighted trace of a holomorphic function on `W` is a.e. strongly measurable. -/
theorem IsHolomorphicOn.aestronglyMeasurable (hT : IsDefining T) (hf : IsHolomorphicOn T f)
    (hφ : Continuous φ) :
    AEStronglyMeasurable (fun z ↦ ‖f z‖ * Real.exp (-φ z)) (area T) :=
  (hf.continuousOn.norm.mul (Real.continuous_exp.comp hφ.neg).continuousOn).aestronglyMeasurable
    hT.isClosed_zeroSet.measurableSet

theorem isHolomorphicOn_of_differentiable {F : Cn n → ℂ} (hF : Differentiable ℂ F) :
    IsHolomorphicOn T F := by
  sorry

theorem fockNorm_rpow {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) {F : Cn n → ℂ} (hF : Continuous F)
    (hφ : Continuous φ) :
    fockNorm φ p F ^ p.toReal =
      ∫⁻ z, ENNReal.ofReal ((‖F z‖ * Real.exp (-φ z)) ^ p.toReal) := by
  sorry

theorem traceNorm_rpow {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) (hT : IsDefining T)
    (hf : IsHolomorphicOn T f) (hφ : Continuous φ) :
    traceNorm φ p T f ^ p.toReal =
      ∫⁻ z, ENNReal.ofReal ((‖f z‖ * Real.exp (-φ z)) ^ p.toReal) ∂area T := by
  sorry

/-- Weights at bounded distance have equivalent norms. -/
theorem fockNorm_le_of_abs_sub_le {C : ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ z, |φ z - ψ z| ≤ C) {F : Cn n → ℂ} (hF : Continuous F) (p : ℝ≥0∞) :
    fockNorm φ p F ≤ ENNReal.ofReal (Real.exp C) * fockNorm ψ p F := by
  sorry

theorem traceNorm_le_of_abs_sub_le {C : ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ z, |φ z - ψ z| ≤ C) (hT : IsDefining T) (hf : IsHolomorphicOn T f) (p : ℝ≥0∞) :
    traceNorm φ p T f ≤ ENNReal.ofReal (Real.exp C) * traceNorm ψ p T f := by
  sorry

/-- For a weight of class `C²` the bounds on the Levi form hold pointwise. -/
theorem isWeight_iff_of_contDiff {m M : ℝ} (hφ : ContDiff ℝ 2 φ) :
    IsWeight m M φ ↔ 0 < m ∧ ∀ z v, levi φ z v ∈ Icc (m * ‖v‖ ^ 2) (M * ‖v‖ ^ 2) := by
  sorry

theorem IsWeight.add_mul_norm_sub_sq {m M N : ℝ} (hφ : IsWeight m M φ) (hN : 0 < m + N)
    (z₀ : Cn n) : IsWeight (m + N) (M + N) (fun z ↦ φ z + N * ‖z - z₀‖ ^ 2) := by
  sorry

end FH
