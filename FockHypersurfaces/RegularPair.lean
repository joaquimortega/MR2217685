/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.FlatMass
public import FockHypersurfaces.Norms

/-!
# Smooth weights adapted to the density hypotheses

See `blueprint/M13_RegularPair.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- A smooth weight `φ` and a smooth function `L` such that `φ - L` is a strictly plurisubharmonic
weight and `log |T| - L` is a singularity along `W = {T = 0}`: it is `≤ 0`, and `≥ -C` at distance
`≥ η` from `W`. -/
structure IsRegularPair (c M C η : ℝ) (T : Cn n → ℂ) (φ L : Cn n → ℝ) : Prop where
  contDiff_weight : ContDiff ℝ ∞ φ
  contDiff_log : ContDiff ℝ ∞ L
  pos : 0 < c
  weight_mem : ∀ z v, levi φ z v ∈ Icc 0 (M * ‖v‖ ^ 2)
  log_mem : ∀ z v, levi L z v ∈ Icc 0 (M * ‖v‖ ^ 2)
  le_sub : ∀ z v, c * ‖v‖ ^ 2 ≤ levi φ z v - levi L z v
  norm_le : ∀ z, ‖T z‖ ≤ Real.exp (L z)
  le_norm : ∀ z, (∀ w ∈ zeroSet T, η ≤ dist z w) → Real.exp (L z) ≤ C * ‖T z‖

/-- The density hypothesis of Theorem 1 at one scale `r` gives a regular pair. -/
theorem exists_isRegularPair (n : ℕ) {m M ε r c : ℝ} (hε : 0 < ε) (hr : 0 < r) (hc : 0 < c) :
    ∃ c' M' C₁ : ℝ, 0 < c' ∧ ∀ η > 0, ∃ C : ℝ, ∀ (φ : Cn n → ℝ) (T : Cn n → ℂ),
      IsWeight m M φ → IsDefining T → IsUniformlyFlat ε T →
      (∀ z v, leviMass (fun x ↦ Real.log ‖T x‖) z r v ≤
        ENNReal.ofReal (1 - c) * leviMass φ z r v) →
      ∃ φ' L : Cn n → ℝ, IsRegularPair c' M' C η T φ' L ∧ ∀ z, |φ' z - φ z| ≤ C₁ := by
  sorry

/-- The hypothesis under which sampling is proved: `Λ` is an average of `log |T|` over a circled
probability measure `μ`, and at every point the Levi form of `Λ` exceeds that of `φ` by at least
`c` in some direction. -/
structure IsDominating (c C ρ : ℝ) (T : Cn n → ℂ) (φ Λ : Cn n → ℝ) (μ : Measure (Cn n)) :
    Prop where
  contDiff_weight : ContDiff ℝ 2 φ
  contDiff_log : ContDiff ℝ 2 Λ
  pos : 0 < c
  isProbabilityMeasure : IsProbabilityMeasure μ
  ae_mem : ∀ᵐ ζ ∂μ, ζ ∈ closedBall 0 ρ
  circled : ∀ a : ℂ, ‖a‖ = 1 → μ.map (fun ζ ↦ a • ζ) = μ
  ae_ne_zero : ∀ z, ∀ᵐ ζ ∂μ, T (z + ζ) ≠ 0
  integrable : ∀ z, Integrable (fun ζ ↦ Real.log ‖T (z + ζ)‖) μ
  eq_integral : ∀ z, Λ z = ∫ ζ, Real.log ‖T (z + ζ)‖ ∂μ
  integral_le : ∀ z, ∫ ζ, φ (z + ζ) ∂μ ≤ φ z + C
  exists_levi : ∀ z, ∃ v : Cn n, ‖v‖ = 1 ∧ levi φ z v + c ≤ levi Λ z v

/-- The density hypothesis of Theorem 2 at one scale `r` gives the domination hypothesis. -/
theorem exists_isDominating (n : ℕ) {m M r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ c' C C₁ ρ : ℝ, 0 < c' ∧ 0 ≤ ρ ∧ ∀ (φ : Cn n → ℝ) (T : Cn n → ℂ), IsWeight m M φ →
      IsDefining T →
      (∀ z, ∃ v ≠ 0, ENNReal.ofReal (1 + c) * leviMass φ z r v ≤
        leviMass (fun x ↦ Real.log ‖T x‖) z r v) →
      ∃ (φ' Λ : Cn n → ℝ) (μ : Measure (Cn n)), IsDominating c' C ρ T φ' Λ μ ∧
        IsWeight m M φ' ∧ ∀ z, |φ' z - φ z| ≤ C₁ := by
  sorry

end FH
