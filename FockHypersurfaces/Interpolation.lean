/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Patching
public import FockHypersurfaces.Twisted
public import FockHypersurfaces.Area
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Theorem 1: interpolation

See `blueprint/M16_Interpolation.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- Pointwise form of the interpolation theorem: the extension is controlled at `z` by the size of
`f` near `z`, with exponential decay. -/
theorem exists_extension_pointwise (n : ℕ) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ η > 0, ∀ c C₀ : ℝ, 0 < c → ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∀ (T : Cn n → ℂ) (φ L : Cn n → ℝ),
      IsDefining T → IsUniformlyFlat ε T → IsRegularPair c M C₀ η T φ L →
      ∀ f : Cn n → ℂ, IsHolomorphicOn T f → ∀ B : Cn n → ℝ, Measurable B → (∀ z, 0 ≤ B z) →
        BddAbove (range B) →
        (∀ z, ∀ w ∈ zeroSet T ∩ ball z 2, ‖f w‖ * Real.exp (-φ w) ≤ B z) →
        ∃ F : Cn n → ℂ, Differentiable ℂ F ∧ (∀ z ∈ zeroSet T, F z = f z) ∧
          ∀ z, (‖F z‖ * Real.exp (-φ z)) ^ 2 ≤
            C * ∫ ζ, B ζ ^ 2 * Real.exp (-κ * ‖z - ζ‖) := by
  sorry

/-- **Theorem 1, quantitative form.** The density condition is needed at one scale `r` only, and
the norm of the extension is bounded by a constant depending only on the parameters. -/
theorem exists_extension (n : ℕ) {m M ε r c : ℝ} (hε : 0 < ε) (hr : 0 < r) (hc : 0 < c)
    {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ C : ℝ≥0, ∀ (φ : Cn n → ℝ) (T : Cn n → ℂ), IsWeight m M φ → IsDefining T →
      IsUniformlyFlat ε T →
      (∀ z v, leviMass (fun x ↦ Real.log ‖T x‖) z r v ≤
        ENNReal.ofReal (1 - c) * leviMass φ z r v) →
      ∀ f : Cn n → ℂ, IsHolomorphicOn T f → traceNorm φ p T f < ⊤ →
        ∃ F : Cn n → ℂ, Differentiable ℂ F ∧ (∀ z ∈ zeroSet T, F z = f z) ∧
          fockNorm φ p F ≤ C * traceNorm φ p T f := by
  sorry

theorem leviMass_zero (u : Cn n → ℝ) (z : Cn n) (r : ℝ) : leviMass u z r 0 = 0 := by
  simp [leviMass, levi]

/-- **Theorem 1** (p. 81). A uniformly flat hypersurface with `D⁺(W) < 1` is an interpolation
hypersurface, for all `0 < p ≤ ∞`. -/
theorem theorem1 {m M ε : ℝ} {φ : Cn n → ℝ} {T : Cn n → ℂ} (hφ : IsWeight m M φ)
    (hT : IsDefining T) (hW : IsUniformlyFlat ε T) (hD : upperDensity φ T < 1) {p : ℝ≥0∞}
    (hp : p ≠ 0) : IsInterpolating φ p T := by
  obtain ⟨b, hb1, hb2⟩ := exists_between hD
  have h1 := eventually_lt_of_limsup_lt hb1
  obtain ⟨r, hr, hr0⟩ := (h1.and (eventually_gt_atTop 0)).exists
  have hbt : b ≠ ⊤ := (hb2.trans ENNReal.one_lt_top).ne
  have hb' : b.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal hbt ENNReal.one_ne_top).2 hb2; simpa using this
  obtain ⟨C, hC⟩ := exists_extension n (m := m) (M := M) hW.pos hr0 (sub_pos.2 hb') hp
  intro f hf hfin
  obtain ⟨F, hF, hFf, hFn⟩ := hC φ T hφ hT hW (by
    intro z v
    rw [sub_sub_cancel, ENNReal.ofReal_toReal hbt]
    rcases eq_or_ne v 0 with rfl | hv
    · simp [leviMass_zero]
    have hm := hφ.leviMass_mem z v r
    have hpos : leviMass φ z r v ≠ 0 := by
      refine (lt_of_lt_of_le ?_ hm.1).ne'
      have := norm_pos_iff.2 hv
      have := hφ.pos
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
        (measure_ball_pos _ _ hr0).ne'
    have hfi : leviMass φ z r v ≠ ⊤ :=
      (hm.2.trans_lt (ENNReal.mul_lt_top (by simp) measure_ball_lt_top)).ne
    have : leviMass (fun x ↦ Real.log ‖T x‖) z r v / leviMass φ z r v ≤ b := by
      refine le_trans ?_ hr.le
      refine le_trans ?_ (le_iSup _ z)
      exact le_iSup₂ (f := fun (v : Cn n) (_ : v ≠ 0) ↦
        leviMass (fun x ↦ Real.log ‖T x‖) z r v / leviMass φ z r v) v hv
    exact (ENNReal.div_le_iff hpos hfi).1 this) f hf hfin
  exact ⟨F, ⟨hF, hFn.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)⟩, hFf⟩

end FH
