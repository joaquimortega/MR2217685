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

/-- **Theorem 3** (p. 104), corrected. Differences from the printed statement: `φ` is of class
`C²`; `Γ` is assumed to be separated (this does not follow from the separation of `Σ`); the `Λ_γ`
are separated and their densities are `≤ 1 - c` uniformly in `γ`, at a common scale `s`, with the
density of p. 81, `(π/2) #(Λ_γ ∩ D(w, s)) / ∫_{D(w, s)} ∂∂̄φ(γ, ·)` (with the one of p. 99, which
lacks the factor `π/2`, the statement would be false); and condition (9) has a uniform gap `c` and
the constant `1/(2r²)` instead of `1/r²`, which makes it weaker than the printed one. -/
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
`#(Γ ∩ D(z, r)) / (2 r²)`, is not sufficient, for any `p`, even for `φ(z, w) = |z|² + |w|²`, with a
uniform gap in all hypotheses, and with either normalisation of the density of the `Λ_γ`. -/
theorem theorem4_printed_constant_false :
    ∃ (δ c r s : ℝ) (Γ : Set ℂ) (Λ : ℂ → Set ℂ), 0 < c ∧ 0 < r ∧ 0 < s ∧ IsSeparated δ Γ ∧
      (∀ γ ∈ Γ, IsSeparated δ (Λ γ)) ∧
      (∀ γ ∈ Γ, ∀ w, (1 + c) * lineMass (fun x ↦ ‖x‖ ^ 2) γ w s ≤ count (Λ γ) w s) ∧
      (∀ x : Cn 2, (1 + c) * (leviMatrix (fun x : Cn 2 ↦ ‖x‖ ^ 2) x).det.re ≤
        count Γ (x 0) r / r ^ 2 * (leviMatrix (fun x : Cn 2 ↦ ‖x‖ ^ 2) x 1 1).re) ∧
      ∀ p : ℝ≥0∞, p ≠ 0 → ¬ IsSamplingSeq (fun x : Cn 2 ↦ ‖x‖ ^ 2) p (lineSeq Γ Λ) := by
  sorry

end FH
