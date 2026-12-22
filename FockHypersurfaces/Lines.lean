/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Sampling
public import TauCeti.Analysis.Complex.PrescribedZeros

/-!
# Families of parallel lines, and sequences in the plane

See `blueprint/M19_Lines.md`. The hypersurface `{x ; x 0 ∈ Γ}` is a discrete set for `n = 1` and
`Γ × ℂ` for `n = 2`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- A uniformly separated set is the zero set of an entire function with simple zeros. -/
theorem exists_entire_zeros {δ : ℝ} {Γ : Set ℂ} (hΓ : IsSeparated δ Γ) :
    ∃ σ : ℂ → ℂ, Differentiable ℂ σ ∧ (∀ z, σ z = 0 ↔ z ∈ Γ) ∧ ∀ z ∈ Γ, deriv σ z ≠ 0 := by
  sorry

variable {σ : ℂ → ℂ} {Γ : Set ℂ}

theorem isDefining_coord (hσ : Differentiable ℂ σ) (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ)
    (h1 : ∀ z ∈ Γ, deriv σ z ≠ 0) : IsDefining (fun x : Cn (n + 1) ↦ σ (x 0)) := by
  sorry

theorem isUniformlyFlat_coord {δ : ℝ} (hΓ : IsSeparated δ Γ) (hσ : Differentiable ℂ σ)
    (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ) (h1 : ∀ z ∈ Γ, deriv σ z ≠ 0) :
    IsUniformlyFlat (δ / 2) (fun x : Cn (n + 1) ↦ σ (x 0)) := by
  sorry

/-- The Lelong–Poincaré formula in the plane: `∂∂̄ log |σ| = (π/2) ∑_{γ ∈ Γ} δ_γ`. -/
theorem integral_log_norm_mul_levi_one {δ : ℝ} (hΓ : IsSeparated δ Γ)
    (hσ : Differentiable ℂ σ) (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ) (h1 : ∀ z ∈ Γ, deriv σ z ≠ 0)
    {χ : Cn 1 → ℝ} (hχ : IsTest univ χ) (v : Cn 1) :
    ∫ x, Real.log ‖σ (x 0)‖ * levi χ x v = Real.pi / 2 * ‖v‖ ^ 2 * ∑' γ : Γ, χ !₂[(γ : ℂ)] := by
  sorry

/-- The Lelong–Poincaré formula for a family of parallel lines in `ℂ²`. -/
theorem integral_log_norm_mul_levi_two {δ : ℝ} (hΓ : IsSeparated δ Γ)
    (hσ : Differentiable ℂ σ) (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ) (h1 : ∀ z ∈ Γ, deriv σ z ≠ 0)
    {χ : Cn 2 → ℝ} (hχ : IsTest univ χ) (v : Cn 2) :
    ∫ x, Real.log ‖σ (x 0)‖ * levi χ x v =
      Real.pi / 2 * ‖v 0‖ ^ 2 * ∑' γ : Γ, ∫ ζ, χ !₂[(γ : ℂ), ζ] := by
  sorry

/-- For `n = 1` the area is the counting measure. -/
theorem lintegral_area_one (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ) (hΓ : Γ.Countable) (h : Cn 1 → ℝ≥0∞) :
    ∫⁻ x, h x ∂area (fun x : Cn 1 ↦ σ (x 0)) = ∑' γ : Γ, h !₂[(γ : ℂ)] := by
  sorry

/-- For `n = 2` the area is, up to a universal factor, the sum of the areas of the lines. -/
theorem exists_lintegral_area_two :
    ∃ a : ℝ≥0, 0 < a ∧ ∀ (σ : ℂ → ℂ) (Γ : Set ℂ), (∀ z, σ z = 0 ↔ z ∈ Γ) → Γ.Countable →
      ∀ h : Cn 2 → ℝ≥0∞, Measurable h →
        ∫⁻ x, h x ∂area (fun x : Cn 2 ↦ σ (x 0)) = a * ∑' γ : Γ, ∫⁻ ζ, h !₂[(γ : ℂ), ζ] := by
  sorry

/-- A `C²` weight on `ℂ²` restricts to a weight on each line `{γ} × ℂ`. -/
theorem IsWeight.restrict_line {m M : ℝ} {φ : Cn 2 → ℝ} (hφ : IsWeight m M φ)
    (hφ2 : ContDiff ℝ 2 φ) (γ : ℂ) : IsWeight m M (fun x : Cn 1 ↦ φ !₂[γ, x 0]) := by
  sorry

end FH
