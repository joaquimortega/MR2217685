/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Defs
public import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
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

/-- The norm of an antilinear functional on `ℂⁿ` is the Euclidean norm of its coefficients. -/
theorem norm_sq_antilinear (g : Cn n →L⋆[ℂ] ℂ) :
    ‖g‖ ^ 2 = ∑ j, ‖g (EuclideanSpace.single j 1)‖ ^ 2 := by
  set a : Cn n := WithLp.toLp 2 fun j ↦ g (EuclideanSpace.single j 1)
  have ha : ∑ j, ‖g (EuclideanSpace.single j 1)‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have hv (v : Cn n) : g v = inner ℂ v a := by
    have : v = ∑ j, v j • EuclideanSpace.single j (1 : ℂ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp [map_sum, PiLp.inner_apply, a, mul_comm]
  rw [ha]
  congr 1
  apply le_antisymm
  · refine g.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
    rw [hv, mul_comm]; exact norm_inner_le_norm v a
  · by_cases h : a = 0
    · simp [h]
    · have h1 := g.le_opNorm a
      rw [hv, inner_self_eq_norm_sq_to_K] at h1
      have h2 : 0 < ‖a‖ := norm_pos_iff.2 h
      simp at h1
      nlinarith

/-- An antilinear functional on `ℂⁿ` in coordinates. -/
theorem eq_sum_innerSLFlip (g : Cn n →L⋆[ℂ] ℂ) :
    g = ∑ j, g (EuclideanSpace.single j 1) •
      (innerSLFlip ℂ (EuclideanSpace.single j (1 : ℂ)) : Cn n →L⋆[ℂ] ℂ) := by
  ext v
  have : v = ∑ j, v j • EuclideanSpace.single j (1 : ℂ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [this]
  simp [map_sum, sum_apply, mul_comm, EuclideanSpace.inner_single_right]

/-- A map with values in the antilinear functionals is smooth if its values are. -/
theorem contDiff_antilinear {g : Cn n → (Cn n →L⋆[ℂ] ℂ)}
    (h : ∀ v, ContDiff ℝ ∞ fun z ↦ g z v) : ContDiff ℝ ∞ g := by
  rw [show g = fun z ↦ ∑ j, g z (EuclideanSpace.single j 1) •
    (innerSLFlip ℂ (EuclideanSpace.single j (1 : ℂ)) : Cn n →L⋆[ℂ] ℂ) from
      funext fun z ↦ eq_sum_innerSLFlip _]
  exact ContDiff.sum fun j _ ↦ (h _).smul contDiff_const

/-- `∂̄u` is a smooth closed form. -/
theorem isClosedForm_dbar {u : Cn n → ℂ} (hu : ContDiff ℝ ∞ u) :
    IsClosedForm (conjWirtingerDeriv u) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  refine ⟨contDiff_antilinear fun v ↦ ?_, fun z v w ↦ ?_⟩
  · simp only [conjWirtingerDeriv_apply]
    have h (w : Cn n) : ContDiff ℝ ∞ fun z ↦ fderiv ℝ u z w := hd.clm_apply contDiff_const
    exact (contDiff_const (c := (2 : ℂ)⁻¹)).mul ((h v).add ((contDiff_const (c := I)).mul (h _)))
  · have hz : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) z :=
      (hd.differentiable (by simp) z).hasFDerivAt
    have hs : IsSymmSndFDerivAt ℝ u z := hu.contDiffAt.isSymmSndFDerivAt (by simp)
    have key (a b : Cn n) : conjWirtingerDeriv (fun y ↦ conjWirtingerDeriv u y b) z a =
        (4 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ u) z a b + I * fderiv ℝ (fderiv ℝ u) z a (I • b)
          + I * fderiv ℝ (fderiv ℝ u) z (I • a) b - fderiv ℝ (fderiv ℝ u) z (I • a) (I • b)) := by
      have hb (b : Cn n) := hz.clm_apply (hasFDerivAt_const b z)
      have h := ((hb b).add ((hb (I • b)).const_smul I)).const_smul (2 : ℂ)⁻¹
      have h' : HasFDerivAt (fun y ↦ conjWirtingerDeriv u y b) _ z :=
        h.congr_of_eventuallyEq (.of_forall fun y ↦ conjWirtingerDeriv_apply u y b)
      rw [conjWirtingerDeriv_apply, h'.fderiv]
      simp
      ring_nf
      simp
      ring
    rw [key, key, hs v w, hs v (I • w), hs (I • v) w, hs (I • v) (I • w)]
    ring

end FH
