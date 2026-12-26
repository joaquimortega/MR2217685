/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Area
public import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# The area of the graph of a holomorphic function

The area `μHE[2m]` of the graph `x ↦ (x, g x)` of a holomorphic function `g` of `m` variables, in
unitary coordinates of `ℂᵐ⁺¹`, has density `1 + |∂g|²`; see `blueprint/M21_Omitted.md`, part N.
-/

open MeasureTheory Metric Set Complex Filter Topology Module
open scoped ENNReal NNReal ContDiff InnerProductSpace

public section

namespace FH

variable {m : ℕ}

private theorem det_id_add_inner_smul (w : Cn m) :
    LinearMap.det (LinearMap.id + (innerSL ℂ w : Cn m →ₗ[ℂ] ℂ).smulRight w) =
      1 + (‖w‖ : ℂ) ^ 2 := by
  set b := (EuclideanSpace.basisFun (Fin m) ℂ).toBasis
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id, LinearMap.toMatrix_smulRight,
    Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  simp only [b, dotProduct, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    Function.comp_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
  rw [show (‖w‖ : ℂ) ^ 2 = ⟪w, w⟫_ℂ from (inner_self_eq_norm_sq_to_K w).symm, PiLp.inner_apply]
  simp only [RCLike.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [EuclideanSpace.inner_single_right, one_mul, mul_comm]

private theorem real_inner_Cn {k : ℕ} (x y : Cn k) : ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  simp [PiLp.inner_apply, Complex.inner, Complex.re_sum]

/-- The Jacobian of the graph `x ↦ (x, a x)` of a complex linear form, in unitary coordinates. -/
private theorem normDet_graph (A : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℂ] Cn (m + 1)) (a : Cn m →L[ℂ] ℂ)
    (f : Cn m →ₗ[ℝ] Cn (m + 1)) (hf : ∀ x, f x = A (WithLp.toLp 2 (x, a x))) :
    f.normDet = 1 + ‖a‖ ^ 2 := by
  set w : Cn m := (InnerProductSpace.toDual ℂ (Cn m)).symm a with hw
  have ha : ∀ x, a x = ⟪w, x⟫_ℂ := fun x ↦ by simp [hw]
  have hnw : ‖a‖ = ‖w‖ := by rw [hw, LinearIsometryEquiv.norm_map]
  set g : Cn m →ₗ[ℂ] Cn m := LinearMap.id + (innerSL ℂ w : Cn m →ₗ[ℂ] ℂ).smulRight w with hg
  have h : f.adjoint ∘ₗ f = g.restrictScalars ℝ := by
    refine LinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, hf, hf]
    simp only [real_inner_Cn, A.inner_map_map, WithLp.prod_inner_apply,
      ha, hg, LinearMap.restrictScalars_apply, LinearMap.add_apply,
      LinearMap.id_apply, LinearMap.smulRight_apply, inner_add_left, inner_smul_left]
    simp [mul_comm]
  have h2 := f.normDet_sq
  rw [h, LinearMap.det_restrictScalars, hg, det_id_add_inner_smul, Algebra.norm_complex_apply]
    at h2
  have h3 : f.normDet ^ 2 = (1 + ‖w‖ ^ 2) ^ 2 := by
    have : Complex.normSq (1 + (‖w‖ : ℂ) ^ 2) = (1 + ‖w‖ ^ 2) ^ 2 := by
      rw [show (1 + (‖w‖ : ℂ) ^ 2) = ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.normSq_ofReal, ← sq]
    rw [this] at h2
    exact_mod_cast h2
  rw [hnw]
  exact (sq_eq_sq₀ f.normDet_nonneg (by positivity)).1 h3

/-- The norm of a linear form which vanishes on the tangent space of a graph. -/
theorem norm_sq_of_graph (A : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℂ] Cn (m + 1)) (a : Cn m →L[ℂ] ℂ)
    (L : Cn (m + 1) →L[ℂ] ℂ) (h : ∀ x, L (A (WithLp.toLp 2 (x, a x))) = 0) :
    ‖L‖ ^ 2 = ‖L (A (WithLp.toLp 2 (0, 1)))‖ ^ 2 * (1 + ‖a‖ ^ 2) := by
  set w : Cn m := (InnerProductSpace.toDual ℂ (Cn m)).symm a with hw
  have ha : ∀ x, a x = ⟪w, x⟫_ℂ := fun x ↦ by simp [hw]
  have hnw : ‖a‖ = ‖w‖ := by rw [hw, LinearIsometryEquiv.norm_map]
  set c : ℂ := L (A (WithLp.toLp 2 (0, 1)))
  set v : Cn (m + 1) := (starRingEnd ℂ) c • A (WithLp.toLp 2 (-w, 1)) with hv
  have hL : L = innerSL ℂ v := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    obtain ⟨⟨x, y⟩, rfl⟩ : ∃ p : Cn m × ℂ, A (WithLp.toLp 2 p) = z :=
      ⟨(A.symm z).ofLp, by simp⟩
    have hsplit : WithLp.toLp 2 (x, y) =
        WithLp.toLp 2 (x, a x) + (y - a x) • WithLp.toLp 2 ((0 : Cn m), (1 : ℂ)) := by
      rw [← WithLp.toLp_smul, ← WithLp.toLp_add]
      simp
    rw [innerSL_apply_apply, hv, inner_smul_left, A.inner_map_map, hsplit, map_add, map_add,
      h, zero_add, map_smul, map_smul, smul_eq_mul, ← hsplit, WithLp.prod_inner_apply]
    simp [c, ha, inner_neg_left, sub_eq_add_neg, add_comm, mul_comm]
  rw [hL, innerSL_apply_norm, hv, norm_smul, A.norm_map, RCLike.norm_conj, mul_pow,
    WithLp.prod_norm_sq_eq_of_L2, hnw]
  simp [add_comm]

variable {g : Cn m → ℂ} {s : Set (Cn m)}
  (A : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℂ] Cn (m + 1)) (p : Cn (m + 1))

private theorem hasFDerivAt_graph {x : Cn m} (hg : DifferentiableAt ℂ g x) :
    HasFDerivAt (𝕜 := ℂ) (fun x ↦ p + A (WithLp.toLp 2 (x, g x)))
      ((coordsCLM A).comp ((ContinuousLinearMap.id ℂ (Cn m)).prod (fderiv ℂ g x))) x := by
  have h := ((coordsCLM A).hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk hg.hasFDerivAt)).const_add p
  simpa only [Function.comp_def, coordsCLM_apply, id_eq] using h

private theorem injective_graph : InjOn (fun x ↦ p + A (WithLp.toLp 2 (x, g x))) s :=
  fun _ _ _ _ h ↦ (Prod.ext_iff.1 (WithLp.toLp_injective 2 (A.injective (add_left_cancel h)))).1

private theorem fderiv_graph {x : Cn m} (hg : DifferentiableAt ℂ g x) :
    Function.Injective (fderiv ℝ (fun x ↦ p + A (WithLp.toLp 2 (x, g x))) x) ∧
      (fderiv ℝ (fun x ↦ p + A (WithLp.toLp 2 (x, g x))) x).normDet =
        1 + ‖fderiv ℂ g x‖ ^ 2 := by
  have h := (hasFDerivAt_graph A p hg).restrictScalars ℝ
  rw [h.fderiv]
  refine ⟨fun u v huv ↦ ?_, normDet_graph A (fderiv ℂ g x) _ fun u ↦ by simp⟩
  have : WithLp.toLp 2 (u, fderiv ℂ g x u) = WithLp.toLp 2 (v, fderiv ℂ g x v) :=
    A.injective (by simpa using huv)
  exact (Prod.ext_iff.1 (WithLp.toLp_injective 2 this)).1

/-- The area formula for the graph of a holomorphic function, Bochner integrals. -/
theorem setIntegral_graph (hs : MeasurableSet s) (hg : ∀ x ∈ s, DifferentiableAt ℂ g x)
    (f : Cn (m + 1) → ℝ) :
    ∫ z in (fun x ↦ p + A (WithLp.toLp 2 (x, g x))) '' s, f z ∂μHE[2 * m] =
      ∫ x in s, (1 + ‖fderiv ℂ g x‖ ^ 2) * f (p + A (WithLp.toLp 2 (x, g x))) := by
  rw [← finrank_real_Cn m, TauCeti.integral_image_eq_integral_normDet_fderiv_smul
    (f := fun x ↦ p + A (WithLp.toLp 2 (x, g x))) hs
    (fun x hx ↦ ((hasFDerivAt_graph A p (hg x hx)).restrictScalars ℝ).differentiableAt)
    (fun x hx ↦ (fderiv_graph A p (hg x hx)).1) (injective_graph A p)]
  exact setIntegral_congr_fun hs fun x hx ↦ by
    simp only [(fderiv_graph A p (hg x hx)).2, smul_eq_mul]

/-- The area of the graph of a holomorphic function. -/
theorem area_graph (hs : MeasurableSet s) (hg : ∀ x ∈ s, DifferentiableAt ℂ g x) :
    μHE[2 * m] ((fun x ↦ p + A (WithLp.toLp 2 (x, g x))) '' s) =
      ∫⁻ x in s, ENNReal.ofReal (1 + ‖fderiv ℂ g x‖ ^ 2) := by
  have h := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul
    (f := fun x ↦ p + A (WithLp.toLp 2 (x, g x))) hs
    (fun x hx ↦ ((hasFDerivAt_graph A p (hg x hx)).restrictScalars ℝ).differentiableAt)
    (fun x hx ↦ (fderiv_graph A p (hg x hx)).1) (injective_graph A p) 1
  simp only [Pi.one_apply, lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one] at h
  rw [← finrank_real_Cn m, h]
  exact setLIntegral_congr_fun hs fun x hx ↦ by simp only [(fderiv_graph A p (hg x hx)).2]

end FH
