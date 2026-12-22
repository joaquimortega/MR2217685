/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.MaximumPrinciple

/-!
# Theorem 2: sampling

See `blueprint/M18_Sampling.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- Both sampling inequalities, for all exponents, under the domination hypothesis. -/
theorem sampling_of_isDominating (n : ℕ) {m M ε c C ρ : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hρ : 0 ≤ ρ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ K : ℝ≥0, ∀ (φ Λ : Cn n → ℝ) (T : Cn n → ℂ) (μ : Measure (Cn n)), IsWeight m M φ →
      IsDefining T → IsUniformlyFlat ε T → IsDominating c C ρ T φ Λ μ →
      ∀ F : Cn n → ℂ, MemFock φ p F →
        fockNorm φ p F ≤ K * traceNorm φ p T F ∧ traceNorm φ p T F ≤ K * fockNorm φ p F := by
  sorry

/-- **Theorem 2, quantitative form.** The density condition is needed at one scale `r` only. -/
theorem exists_sampling_constant (n : ℕ) {m M ε r c : ℝ} (hε : 0 < ε) (hr : 0 < r) (hc : 0 < c)
    {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ K : ℝ≥0, ∀ (φ : Cn n → ℝ) (T : Cn n → ℂ), IsWeight m M φ → IsDefining T →
      IsUniformlyFlat ε T →
      (∀ z, ∃ v ≠ 0, ENNReal.ofReal (1 + c) * leviMass φ z r v ≤
        leviMass (fun x ↦ Real.log ‖T x‖) z r v) →
      ∀ F : Cn n → ℂ, MemFock φ p F →
        fockNorm φ p F ≤ K * traceNorm φ p T F ∧ traceNorm φ p T F ≤ K * fockNorm φ p F := by
  sorry

/-- **Theorem 2** (p. 81). A uniformly flat hypersurface with `D⁻(W) > 1` is a sampling
hypersurface, for all `0 < p ≤ ∞`. -/
theorem theorem2 {m M ε : ℝ} {φ : Cn n → ℝ} {T : Cn n → ℂ} (hφ : IsWeight m M φ)
    (hT : IsDefining T) (hW : IsUniformlyFlat ε T) (hD : 1 < lowerDensity φ T) {p : ℝ≥0∞}
    (hp : p ≠ 0) : IsSampling φ p T := by
  sorry

end FH
