/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Defs

/-!
# Uniformly flat hypersurfaces are uniform graphs

See `blueprint/M08_Flat.md` (Proposition 3.2 (A) of the paper).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- The normal discs of a uniformly flat hypersurface: `w` is the only point of `W` at distance
`≤ ‖ν‖` from `w + ν`, for `ν` normal to `W` at `w` with `‖ν‖ < ε`. -/
theorem norm_lt_dist_of_normal {T : Cn n → ℂ} (hT : IsDefining T) {ε : ℝ}
    (hε : IsUniformlyFlat ε T) {w : Cn n} (hw : w ∈ zeroSet T) {ν : Cn n}
    (hν : ν ∈ (fderiv ℂ T w).toLinearMap.kerᗮ) (hνε : ‖ν‖ < ε) {w' : Cn n}
    (hw' : w' ∈ zeroSet T) (hne : w' ≠ w) : ‖ν‖ < dist (w + ν) w' := by
  sorry

/-- **Proposition 3.1.** For `δ ≤ ε` the neighbourhood `N_δ(W)` is, as a set, the disjoint union of
the normal discs of radius `δ`. -/
theorem infDist_lt_iff {T : Cn n → ℂ} (hT : IsDefining T) {ε : ℝ} (hε : IsUniformlyFlat ε T)
    (hW : (zeroSet T).Nonempty) {δ : ℝ} (hδ : δ ≤ ε) (z : Cn n) :
    infDist z (zeroSet T) < δ ↔
      ∃! w, w ∈ zeroSet T ∧ z - w ∈ (fderiv ℂ T w).toLinearMap.kerᗮ ∧ ‖z - w‖ < δ := by
  sorry

/-- **Proposition 3.2 (A).** In coordinates `(x, y)` centred at `w ∈ W`, with `x` in the tangent
space and `y` normal, `W ∩ {‖x‖ < ε, |y| < ε}` is the graph of a holomorphic function `γ` with
`|γ(x)| ≤ ‖x‖² / ε`. -/
theorem exists_graph {m : ℕ} {T : Cn (m + 1) → ℂ} (hT : IsDefining T) {ε : ℝ}
    (hε : IsUniformlyFlat ε T) {w : Cn (m + 1)} (hw : w ∈ zeroSet T) :
    ∃ (A : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℂ] Cn (m + 1)) (γ : Cn m → ℂ),
      (∀ y : ℂ, A (WithLp.toLp 2 (0, y)) ∈ (fderiv ℂ T w).toLinearMap.kerᗮ) ∧
      DifferentiableOn ℂ γ (ball 0 ε) ∧ (∀ x ∈ ball (0 : Cn m) ε, ‖γ x‖ ≤ ‖x‖ ^ 2 / ε) ∧
      ∀ x ∈ ball (0 : Cn m) ε, ∀ y : ℂ, ‖y‖ < ε →
        (w + A (WithLp.toLp 2 (x, y)) ∈ zeroSet T ↔ y = γ x) := by
  sorry

/-- A chart of `W = {T = 0}` near `w`, of size `ρ`, in which `W` is the graph of a function with
Lipschitz constant `1`. -/
structure GraphChart {m : ℕ} (T : Cn (m + 1) → ℂ) (w : Cn (m + 1)) (ρ : ℝ) where
  /-- The unitary change of coordinates. -/
  A : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℂ] Cn (m + 1)
  /-- The function whose graph is `W`. -/
  γ : Cn m → ℂ
  normal : ∀ y : ℂ, A (WithLp.toLp 2 (0, y)) ∈ (fderiv ℂ T w).toLinearMap.kerᗮ
  differentiableOn : DifferentiableOn ℂ γ (ball 0 ρ)
  norm_le : ∀ x ∈ ball (0 : Cn m) ρ, ‖γ x‖ ≤ ‖x‖ / 4
  lipschitz : ∀ x ∈ ball (0 : Cn m) ρ, ∀ x' ∈ ball (0 : Cn m) ρ, ‖γ x - γ x'‖ ≤ ‖x - x'‖
  mem_iff : ∀ x ∈ ball (0 : Cn m) ρ, ∀ y : ℂ, ‖y‖ < ρ →
    (w + A (WithLp.toLp 2 (x, y)) ∈ zeroSet T ↔ y = γ x)

theorem nonempty_graphChart {m : ℕ} {T : Cn (m + 1) → ℂ} (hT : IsDefining T) {ε : ℝ}
    (hε : IsUniformlyFlat ε T) {w : Cn (m + 1)} (hw : w ∈ zeroSet T) {ρ : ℝ}
    (hρε : ρ ≤ ε / 16) : Nonempty (GraphChart T w ρ) := by
  sorry

end FH
