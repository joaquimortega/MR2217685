/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Lines

/-!
# Theorems 3 and 4: sequences on parallel lines

See `blueprint/M20_Sequences.md`. The constants in conditions (9) and (10) of the paper are
corrected, and the conditions are uniform: see `NOTEBOOK.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- **Theorem 3** (p. 104), corrected. Let `Γ` and, uniformly, the `Λ_γ` be separated, let the
density of `Λ_γ` with respect to `φ(γ, ·)` be `≤ 1 - c` uniformly at some scale, and let
`#(Γ ∩ D(z, r)) / (2 r²) ≤ (1 - c) det(√-1∂∂̄φ) / ∂_w∂̄_wφ` at every point. Then `Σ` is an
interpolation sequence. -/
theorem theorem3 {m M δ c r s : ℝ} {φ : Cn 2 → ℝ} (hφ : IsWeight m M φ) (hφ2 : ContDiff ℝ 2 φ)
    {Γ : Set ℂ} {Λ : ℂ → Set ℂ} (hΓ : IsSeparated δ Γ) (hΛ : ∀ γ ∈ Γ, IsSeparated δ (Λ γ))
    (hc : 0 < c) (hr : 0 < r) (hs : 0 < s)
    (hdens : ∀ γ ∈ Γ, ∀ w, Real.pi / 2 * count (Λ γ) w s ≤ (1 - c) * lineMass φ γ w s)
    (h9 : ∀ x : Cn 2, count Γ (x 0) r / (2 * r ^ 2) * (leviMatrix φ x 1 1).re ≤
      (1 - c) * (leviMatrix φ x).det.re)
    {p : ℝ≥0∞} (hp : p ≠ 0) : IsInterpolatingSeq φ p (lineSeq Γ Λ) := by
  sorry

/-- **Theorem 4** (p. 105), corrected as Theorem 3. -/
theorem theorem4 {m M δ c r s : ℝ} {φ : Cn 2 → ℝ} (hφ : IsWeight m M φ) (hφ2 : ContDiff ℝ 2 φ)
    {Γ : Set ℂ} {Λ : ℂ → Set ℂ} (hΓ : IsSeparated δ Γ) (hΛ : ∀ γ ∈ Γ, IsSeparated δ (Λ γ))
    (hc : 0 < c) (hr : 0 < r) (hs : 0 < s)
    (hdens : ∀ γ ∈ Γ, ∀ w, (1 + c) * lineMass φ γ w s ≤ Real.pi / 2 * count (Λ γ) w s)
    (h10 : ∀ x : Cn 2, (1 + c) * (leviMatrix φ x).det.re ≤
      count Γ (x 0) r / (2 * r ^ 2) * (leviMatrix φ x 1 1).re)
    {p : ℝ≥0∞} (hp : p ≠ 0) : IsSamplingSeq φ p (lineSeq Γ Λ) := by
  sorry

/-- Condition (10) with the constant printed in the paper, `#(Γ ∩ D(z, r)) / r²` in place of
`#(Γ ∩ D(z, r)) / (2 r²)`, is not sufficient, even for `φ(z, w) = |z|² + |w|²` and with a uniform
gap in all hypotheses. -/
theorem theorem4_printed_constant_false :
    ∃ (δ c r s : ℝ) (Γ : Set ℂ) (Λ : ℂ → Set ℂ), 0 < c ∧ 0 < r ∧ 0 < s ∧ IsSeparated δ Γ ∧
      (∀ γ ∈ Γ, IsSeparated δ (Λ γ)) ∧
      (∀ γ ∈ Γ, ∀ w, (1 + c) * lineMass (fun x ↦ ‖x‖ ^ 2) γ w s ≤
        Real.pi / 2 * count (Λ γ) w s) ∧
      (∀ x : Cn 2, (1 + c) * (leviMatrix (fun x : Cn 2 ↦ ‖x‖ ^ 2) x).det.re ≤
        count Γ (x 0) r / r ^ 2 * (leviMatrix (fun x : Cn 2 ↦ ‖x‖ ^ 2) x 1 1).re) ∧
      ¬ IsSamplingSeq (fun x : Cn 2 ↦ ‖x‖ ^ 2) ∞ (lineSeq Γ Λ) := by
  sorry

end FH
