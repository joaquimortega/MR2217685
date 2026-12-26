/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Omitted.LelongPoincare
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential

/-!
# The Newton potential of Section 4

Formula (3) and Proposition 4.1; see `blueprint/M21_Omitted.md`, part N.

## Implementation notes

* The Newtonian kernel of `TauCeti` is transferred from `ℝ²ᴺ` to `ℂᴺ` by a linear isometry.
* The test functions are `U₁ - U₂`, the potentials of two radial mollifiers. Only the second mass
  tends to the indicator of the ball: by the mean value property the first one needs no limit.
-/

open MeasureTheory Metric Set Complex Filter Topology Module
open scoped ENNReal NNReal ContDiff Convolution InnerProductSpace Laplacian

public noncomputable section

namespace FH

variable {n N : ℕ}

/-! ### The kernel `|x|^{2-2N}` in `ℂᴺ` -/

private def kernel (N : ℕ) (x : Cn N) : ℝ :=
  ‖x‖ ^ (2 - 2 * N : ℤ)

/-- The orthonormal basis `e_j, i e_j` of `ℂᴺ` over `ℝ`. -/
private def realBasis (N : ℕ) : OrthonormalBasis ((_ : Fin N) × Fin 2) ℝ (Cn N) :=
  Pi.orthonormalBasis fun _ ↦ Complex.orthonormalBasisOneI

private def toReal (N : ℕ) : Cn N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * N)) :=
  ((realBasis N).reindex
    ((Equiv.sigmaEquivProd _ _).trans (finProdFinEquiv.trans (finCongr (mul_comm N 2))))).repr

/-- The constant between `|x|^{2-2N}` and the Newtonian kernel of `ℝ²ᴺ`. -/
private def kappa (N : ℕ) : ℝ :=
  ((2 * N : ℕ) : ℝ) * (((2 * N : ℕ) : ℝ) - 2) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin (2 * N))) 1)

private theorem kappa_eq (n : ℕ) :
    kappa (n + 2) = 4 * Real.pi ^ (n + 2) / n.factorial := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (2 * (n + 2)))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; lia)
  rw [kappa, measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := n + 2)
    finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity), Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private theorem kappa_pos (n : ℕ) : 0 < kappa (n + 2) := by
  rw [kappa_eq]
  positivity

private theorem kernel_eq (x : Cn (n + 2)) :
    kernel (n + 2) x =
      kappa (n + 2) * TauCeti.newtonianKernel (2 * (n + 2)) (toReal (n + 2) x) := by
  have h : ‖x‖ ^ (2 - ((2 * (n + 2) : ℕ) : ℝ)) = kernel (n + 2) x := by
    rw [kernel, ← Real.rpow_intCast]
    push_cast
    rfl
  rw [TauCeti.newtonianKernel_def, LinearIsometryEquiv.norm_map, h, ← mul_assoc]
  have hk := (kappa_pos n).ne'
  unfold kappa at hk ⊢
  rw [mul_inv_cancel₀ hk, one_mul]

private theorem locallyIntegrable_kernel (n : ℕ) : LocallyIntegrable (kernel (n + 2)) := by
  refine locallyIntegrable_iff.2 fun K hK ↦ ?_
  set Φ := toReal (n + 2)
  have h : IntegrableOn (TauCeti.newtonianKernel (2 * (n + 2))) (Φ '' K) :=
    (TauCeti.locallyIntegrable_newtonianKernel _).integrableOn_isCompact (hK.image Φ.continuous)
  have h2 := (Φ.measurePreserving.integrableOn_image
    Φ.toHomeomorph.measurableEmbedding).1 h
  exact (h2.const_mul (kappa (n + 2))).congr (.of_forall fun x ↦ (kernel_eq x).symm)

private theorem integrableOn_kernel_sub (x : Cn (n + 2)) (R : ℝ) (c : Cn (n + 2)) :
    IntegrableOn (fun y ↦ kernel (n + 2) (x - y)) (ball c R) := by
  have h : LocallyIntegrable fun y ↦ kernel (n + 2) (x - y) := by
    have h5 := (volume.measurePreserving_sub_left x).map_eq
    have h4 := locallyIntegrable_kernel n
    rw [← h5] at h4
    exact (locallyIntegrable_map_homeomorph (Homeomorph.subLeft x)).1 h4
  exact (h.integrableOn_isCompact (isCompact_closedBall c R)).mono_set ball_subset_closedBall

private theorem setIntegral_kernel_eq (x : Cn (n + 2)) (R : ℝ) (c : Cn (n + 2)) :
    ∫ y in ball c R, kernel (n + 2) (x - y) = kappa (n + 2) *
      ∫ y in ball (toReal (n + 2) c) R,
        TauCeti.newtonianKernel (2 * (n + 2)) (toReal (n + 2) x - y) := by
  set Φ := toReal (n + 2)
  rw [← integral_const_mul, ← Φ.measurePreserving.setIntegral_preimage_emb
    Φ.toHomeomorph.measurableEmbedding, Φ.preimage_ball, Φ.symm_apply_apply]
  exact setIntegral_congr_fun measurableSet_ball fun y _ ↦ by rw [kernel_eq, map_sub]

private theorem measureReal_ball_toReal (c : Cn (n + 2)) (R : ℝ) :
    volume.real (ball (toReal (n + 2) c) R) = volume.real (ball c R) := by
  set Φ := toReal (n + 2)
  rw [measureReal_def, measureReal_def, ← Φ.measurePreserving.measure_preimage
    measurableSet_ball.nullMeasurableSet, Φ.preimage_ball, Φ.symm_apply_apply]

/-- The mean value property of the kernel on balls which do not contain the pole. -/
private theorem setIntegral_kernel_of_le {x c : Cn (n + 2)} {R : ℝ} (h : R ≤ ‖x - c‖) :
    ∫ y in ball c R, kernel (n + 2) (x - y) =
      volume.real (ball c R) * kernel (n + 2) (x - c) := by
  rw [setIntegral_kernel_eq, TauCeti.setIntegral_ball_newtonianKernel_sub_of_le_norm_sub
    (by rwa [← map_sub, LinearIsometryEquiv.norm_map]), kernel_eq, map_sub,
    measureReal_ball_toReal]
  ring

private theorem setIntegral_kernel_lt {x c : Cn (n + 2)} {R : ℝ} (hx : x ≠ c) (h : ‖x - c‖ < R) :
    ∫ y in ball c R, kernel (n + 2) (x - y) <
      volume.real (ball c R) * kernel (n + 2) (x - c) := by
  have h2 := TauCeti.setIntegral_ball_newtonianKernel_sub_lt (n := 2 * (n + 2)) (by lia)
    (x := toReal (n + 2) x) (c := toReal (n + 2) c) (R := R)
    ((toReal (n + 2)).injective.ne hx) (by rwa [← map_sub, LinearIsometryEquiv.norm_map])
  rw [setIntegral_kernel_eq, kernel_eq, map_sub, ← measureReal_ball_toReal, mul_left_comm]
  exact mul_lt_mul_of_pos_left h2 (kappa_pos n)

/-! ### Radial mollifiers and their potentials -/

/-- A smooth radial function, positive exactly on `B(0, ρ)`. -/
private def bump (N : ℕ) (c ρ : ℝ) (y : Cn N) : ℝ :=
  Real.smoothTransition (c * (ρ ^ 2 - ‖y‖ ^ 2))

private theorem contDiff_bump (c ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bump N c ρ) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ)))

private theorem bump_eq_zero {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) {y : Cn N} (hy : ρ ≤ ‖y‖) :
    bump N c ρ y = 0 :=
  Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc
    (sub_nonpos.2 (pow_le_pow_left₀ hρ hy 2)))

private theorem tsupport_bump_subset {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) :
    tsupport (bump N c ρ) ⊆ closedBall 0 ρ := by
  refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hy (bump_eq_zero hc hρ (not_le.1 h).le)

private theorem hasCompactSupport_bump {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) :
    HasCompactSupport (bump N c ρ) :=
  (isCompact_closedBall 0 ρ).of_isClosed_subset (isClosed_tsupport _) (tsupport_bump_subset hc hρ)

private theorem integral_bump_pos {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    0 < ∫ y, bump N c ρ y := by
  refine (contDiff_bump c ρ).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hasCompactSupport_bump hc.le hρ.le) (fun y ↦ Real.smoothTransition.nonneg _) (x := 0) ?_
  refine (Real.smoothTransition.pos_of_pos ?_).ne'
  rw [norm_zero]
  exact mul_pos hc (by nlinarith)

/-- A radial function is a superposition of the indicators of the balls. -/
private theorem integral_bump_mul {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) {f : Cn N → ℝ}
    (hf : IntegrableOn f (ball 0 ρ)) :
    ∫ y, bump N c ρ y * f y =
      ∫ s in Ioc 0 ρ, -deriv (fun s ↦ Real.smoothTransition (c * (ρ ^ 2 - s ^ 2))) s *
        ∫ y in ball 0 s, f y := by
  set φ : ℝ → ℝ := fun s ↦ Real.smoothTransition (c * (ρ ^ 2 - s ^ 2)) with hφ
  have hφs : ContDiff ℝ 1 φ :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))
  have hφ' : Continuous (deriv φ) := hφs.continuous_deriv le_rfl
  have hftc (y : Cn N) : bump N c ρ y =
      ∫ s in Ioc 0 ρ, (ball (0 : Cn N) s).indicator (fun _ ↦ -deriv φ s) y := by
    have h1 : ∀ s, (ball (0 : Cn N) s).indicator (fun _ ↦ -deriv φ s) y =
        (Ioi ‖y‖).indicator (fun s ↦ -deriv φ s) s := fun s ↦ by
      classical
      rw [indicator_apply, indicator_apply]
      simp only [mem_ball_zero_iff, mem_Ioi]
    simp_rw [h1]
    rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, sup_of_le_right (norm_nonneg y)]
    rcases le_total ‖y‖ ρ with h | h
    · rw [← intervalIntegral.integral_of_le h, intervalIntegral.integral_neg,
        intervalIntegral.integral_deriv_eq_sub
          (fun s _ ↦ (hφs.differentiable one_ne_zero) s) (hφ'.intervalIntegrable _ _)]
      simp [hφ, bump]
    · rw [Ioc_eq_empty h.not_gt, Measure.restrict_empty, integral_zero_measure,
        bump_eq_zero hc hρ h]
  set F : Cn N × ℝ → ℝ := fun p ↦ (ball (0 : Cn N) p.2).indicator (fun y ↦ -deriv φ p.2 * f y) p.1
  have hF : Integrable F (volume.prod (volume.restrict (Ioc 0 ρ))) := by
    have h1 : Integrable (fun p : Cn N × ℝ ↦ (ball (0 : Cn N) ρ).indicator f p.1 * -deriv φ p.2)
        (volume.prod (volume.restrict (Ioc 0 ρ))) :=
      (hf.integrable_indicator measurableSet_ball).mul_prod
        (hφ'.neg.integrableOn_Ioc)
    have hS : MeasurableSet {p : Cn N × ℝ | ‖p.1‖ < p.2} :=
      measurableSet_lt (by fun_prop) measurable_snd
    refine (h1.indicator hS).congr ?_
    have : ∀ᵐ p : Cn N × ℝ ∂volume.prod (volume.restrict (Ioc 0 ρ)), p.2 ∈ Ioc 0 ρ :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [this] with p hp
    by_cases h : ‖p.1‖ < p.2
    · have h' : ‖p.1‖ < ρ := h.trans_le hp.2
      simp [F, h, h', mul_comm]
    · simp [F, h]
  have hL (y : Cn N) : bump N c ρ y * f y = ∫ s in Ioc 0 ρ, F (y, s) := by
    rw [hftc, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    by_cases h : y ∈ ball (0 : Cn N) s <;> simp [F, h]
  simp_rw [hL]
  rw [integral_integral_swap hF]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp only [F]
  rw [integral_indicator measurableSet_ball, integral_const_mul]

/-- The potential `|·|^{2-2N} * h` of a bump. -/
private def potential (N : ℕ) (c ρ : ℝ) (x : Cn N) : ℝ :=
  ∫ y, bump N c ρ y * kernel N (x - y)

/-- Outside its support a radial mass has the potential of a point mass. -/
private theorem potential_of_le {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) {x : Cn (n + 2)}
    (hx : ρ ≤ ‖x‖) :
    potential (n + 2) c ρ x = (∫ y, bump (n + 2) c ρ y) * kernel (n + 2) x := by
  have h1 := integral_bump_mul (N := n + 2) hc hρ
    (f := fun _ ↦ 1) (integrableOn_const measure_ball_lt_top.ne)
  simp only [mul_one, setIntegral_const, smul_eq_mul] at h1
  rw [potential, integral_bump_mul hc hρ (integrableOn_kernel_sub x ρ 0), h1,
    ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  rw [setIntegral_kernel_of_le (by rw [sub_zero]; exact hs.2.trans hx), sub_zero, mul_assoc]

private theorem potential_eq_convolution {c ρ : ℝ} (x : Cn (n + 2)) :
    potential (n + 2) c ρ x = kappa (n + 2) *
      (TauCeti.newtonianKernel (2 * (n + 2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun Y ↦ bump (n + 2) c ρ ((toReal (n + 2)).symm Y)) (toReal (n + 2) x) := by
  set Φ := toReal (n + 2)
  rw [convolution_eq_swap, ← Φ.measurePreserving.integral_comp
    Φ.toHomeomorph.measurableEmbedding, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Φ.symm_apply_apply, kernel_eq, map_sub,
    Φ]
  ring

private theorem contDiff_potential {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (potential (n + 2) c ρ) := by
  set Φ := toReal (n + 2)
  have hg : ContDiff ℝ (⊤ : ℕ∞) fun Y ↦ bump (n + 2) c ρ (Φ.symm Y) :=
    (contDiff_bump c ρ).comp Φ.symm.toContinuousLinearEquiv.contDiff
  have hgc : HasCompactSupport fun Y ↦ bump (n + 2) c ρ (Φ.symm Y) :=
    (hasCompactSupport_bump hc hρ).comp_homeomorph Φ.symm.toHomeomorph
  rw [show potential (n + 2) c ρ = _ from funext potential_eq_convolution]
  exact contDiff_const.mul ((TauCeti.contDiff_newtonianKernel_convolution hg hgc).comp
    Φ.toContinuousLinearEquiv.contDiff)

private theorem laplacian_potential {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (x : Cn (n + 2)) :
    Δ (potential (n + 2) c ρ) x = -(kappa (n + 2) * bump (n + 2) c ρ x) := by
  set Φ := toReal (n + 2)
  set g := fun Y ↦ bump (n + 2) c ρ (Φ.symm Y) with hg
  have hg2 : ContDiff ℝ 2 g :=
    ((contDiff_bump c ρ).comp Φ.symm.toContinuousLinearEquiv.contDiff).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hgc : HasCompactSupport g :=
    (hasCompactSupport_bump hc hρ).comp_homeomorph Φ.symm.toHomeomorph
  set u := TauCeti.newtonianKernel (2 * (n + 2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hu : ContDiff ℝ 2 u := TauCeti.contDiff_newtonianKernel_convolution (k := 2) hg2 hgc
  have h : potential (n + 2) c ρ = (kappa (n + 2) • u) ∘ Φ := funext potential_eq_convolution
  rw [h, TauCeti.laplacian_comp_linearIsometryEquiv_right, Function.comp_apply,
    InnerProductSpace.laplacian_smul _ hu.contDiffAt,
    TauCeti.laplacian_newtonianKernel_convolution (by lia) (by lia) hg2 hgc]
  simp [hg, Φ.symm_apply_apply]

/-! ### The trace of the Lelong–Poincaré formula -/

private theorem sum_levi_eq (χ : Cn N → ℝ) (x : Cn N) :
    ∑ j : Fin N, levi χ x (EuclideanSpace.single j 1) = Δ χ x / 4 := by
  have h (j : Fin N) (a : Fin 2) : realBasis N ⟨j, a⟩ =
      EuclideanSpace.single j (![1, I] a) := by
    rw [realBasis, Pi.orthonormalBasis_apply]
    simp [Complex.coe_orthonormalBasisOneI]
  have hI (j : Fin N) : (EuclideanSpace.single j I : Cn N) = I • EuclideanSpace.single j 1 := by
    ext k
    by_cases hk : k = j <;> simp [hk]
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis χ (realBasis N)) x,
    Fintype.sum_sigma, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [levi, iteratedFDeriv_two_apply, Fin.sum_univ_two, h, hI]

private theorem sum_ratio_sq {L : Cn N →L[ℂ] ℂ} (hL : L ≠ 0) :
    ∑ j : Fin N, (‖L (EuclideanSpace.single j 1)‖ / ‖L‖) ^ 2 = 1 := by
  set w : Cn N := (InnerProductSpace.toDual ℂ (Cn N)).symm L with hw
  have h : ∑ j : Fin N, ‖L (EuclideanSpace.single j 1)‖ ^ 2 = ‖L‖ ^ 2 := by
    have hn : ‖L‖ = ‖w‖ := by rw [hw, LinearIsometryEquiv.norm_map]
    rw [hn, ← (EuclideanSpace.basisFun (Fin N) ℂ).sum_sq_norm_inner_left w]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply, hw, InnerProductSpace.toDual_symm_apply]
  simp only [div_pow]
  rw [← Finset.sum_div, h, div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hL))]

/-- The trace of the Lelong–Poincaré formula: `Δ log |T| = 2π dA`. -/
private theorem integral_log_mul_laplacian {T : Cn (n + 1) → ℂ} (hT : IsDefining T)
    {χ : Cn (n + 1) → ℝ} (hχ : IsTest univ χ) :
    ∫ x, Real.log ‖T x‖ * Δ χ x = 2 * Real.pi * ∫ ζ, χ ζ ∂surfaceArea T := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hT0 : ∃ z, T z ≠ 0 := by
    by_contra h
    push Not at h
    have : T = fun _ ↦ 0 := funext h
    exact hT.fderiv_ne_zero 0 (h 0) (by rw [this]; simp)
  have hl (u : Cn (n + 1)) : Integrable fun z ↦ Real.log ‖T z‖ * levi χ z u :=
    (locallyIntegrable_log_norm hT.differentiable
      hT0).integrable_smul_right_of_hasCompactSupport
      (continuous_levi hχ2 _) (hasCompactSupport_levi_apply hχ.hasCompactSupport _)
  have hL : ∫ x, Real.log ‖T x‖ * Δ χ x =
      4 * ∑ j, ∫ x, Real.log ‖T x‖ * levi χ x (EuclideanSpace.single j 1) := by
    rw [← integral_finsetSum _ fun j _ ↦ hl _, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [← Finset.mul_sum, sum_levi_eq]
    ring
  have hR : ∑ j : Fin (n + 1), ∫ ζ, χ ζ * (‖fderiv ℂ T ζ (EuclideanSpace.single j 1)‖ /
      ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T = ∫ ζ, χ ζ ∂surfaceArea T := by
    rw [← integral_finsetSum _ fun j _ ↦ (lelongPoincare hT hχ _).1]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hT.isClosed_zeroSet.measurableSet] with ζ hζ
    rw [← Finset.mul_sum, sum_ratio_sq (hT.fderiv_ne_zero ζ hζ), mul_one]
  rw [hL, ← hR]
  simp only [(lelongPoincare hT hχ _).2, ← Finset.mul_sum]
  ring

/-! ### The test functions -/

/-- The mean value property of `log |T|` away from `W`, for radial masses. -/
private theorem integral_bump_mul_log {T : Cn N → ℂ} (hT : Differentiable ℂ T) {z : Cn N}
    {R c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (hρR : ρ < R) (h0 : ∀ x ∈ ball z R, T x ≠ 0) :
    ∫ y, bump N c ρ y * Real.log ‖T (z + y)‖ = (∫ y, bump N c ρ y) * Real.log ‖T z‖ := by
  set u : Cn N → ℝ := fun x ↦ Real.log ‖T x‖ with hu
  have ha (x : Cn N) : AnalyticAt ℂ T x :=
    hT.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ x (mem_univ x)
  have hu2 : ContDiffOn ℝ 2 u (ball z R) := fun x hx ↦
    ((((ha x).contDiffAt (n := 2)).restrict_scalars ℝ).norm ℝ (h0 x hx)
      |>.log (norm_ne_zero_iff.2 (h0 x hx))).contDiffWithinAt
  have hl : ∀ x ∈ ball z R, ∀ v, levi u x v = 0 := fun x hx v ↦
    levi_log_norm_eq_zero (ha x) (h0 x hx) v
  have hk : IsCircledKernel R (bump N c ρ) :=
    ⟨(contDiff_bump c ρ).continuous, fun _ ↦ Real.smoothTransition.nonneg _,
      hasCompactSupport_bump hc hρ,
      (tsupport_bump_subset hc hρ).trans (closedBall_subset_ball hρR),
      fun a ha ζ ↦ by simp [bump, norm_smul, ha]⟩
  have h1 := mul_integral_le_of_levi_nonneg hk hu2 fun x hx v ↦ (hl x hx v).ge
  have h2 := mul_integral_le_of_levi_nonneg hk (u := fun x ↦ -1 * u x) (z := z)
    (contDiffOn_const.mul hu2) fun x hx v ↦ by
      rw [levi_const_mul _ (hu2.contDiffAt (isOpen_ball.mem_nhds hx)), hl x hx v, mul_zero]
  simp only [mul_left_comm (bump N c ρ _) (-1 : ℝ), integral_const_mul] at h2
  rw [mul_comm]
  simp only [hu] at h1 h2
  linarith

/-- `χ = U₁ / m₁ - U₂ / m₂`, the difference of two normalised potentials centred at `z`. -/
private def test (N : ℕ) (z : Cn N) (c₁ ρ₁ c₂ ρ₂ : ℝ) (w : Cn N) : ℝ :=
  potential N c₁ ρ₁ (w - z) / (∫ y, bump N c₁ ρ₁ y) -
    potential N c₂ ρ₂ (w - z) / (∫ y, bump N c₂ ρ₂ y)

private theorem isTest_test {z : Cn (n + 2)} {c₁ ρ₁ c₂ ρ₂ r : ℝ} (hc₁ : 0 < c₁) (hρ₁ : 0 < ρ₁)
    (hc₂ : 0 < c₂) (hρ₂ : 0 < ρ₂) (h₁ : ρ₁ ≤ r) (h₂ : ρ₂ ≤ r) :
    IsTest univ (test (n + 2) z c₁ ρ₁ c₂ ρ₂) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) fun w : Cn (n + 2) ↦ w - z := contDiff_id.sub contDiff_const
  refine ⟨(((contDiff_potential hc₁.le hρ₁.le).comp hs).div_const _).sub
    (((contDiff_potential hc₂.le hρ₂.le).comp hs).div_const _), ?_, subset_univ _⟩
  refine HasCompactSupport.intro (isCompact_closedBall z r) fun w hw ↦ ?_
  have h : r ≤ ‖w - z‖ := by
    rw [mem_closedBall, dist_eq_norm, not_le] at hw
    exact hw.le
  rw [test, potential_of_le hc₁.le hρ₁.le (h₁.trans h), potential_of_le hc₂.le hρ₂.le (h₂.trans h),
    mul_div_cancel_left₀ _ (integral_bump_pos hc₁ hρ₁).ne',
    mul_div_cancel_left₀ _ (integral_bump_pos hc₂ hρ₂).ne', sub_self]

private theorem laplacian_sub_div {f₁ f₂ : Cn N → ℝ} (h1 : ContDiff ℝ 2 f₁)
    (h2 : ContDiff ℝ 2 f₂) (z w : Cn N) (m₁ m₂ : ℝ) :
    Δ (fun w ↦ f₁ (w - z) / m₁ - f₂ (w - z) / m₂) w = Δ f₁ (w - z) / m₁ - Δ f₂ (w - z) / m₂ := by
  set g₁ : Cn N → ℝ := fun w ↦ f₁ (w + -z) with hg₁
  set g₂ : Cn N → ℝ := fun w ↦ f₂ (w + -z) with hg₂
  have k1 : ContDiff ℝ 2 g₁ := h1.comp (contDiff_id.add contDiff_const)
  have k2 : ContDiff ℝ 2 g₂ := h2.comp (contDiff_id.add contDiff_const)
  have h : (fun w ↦ f₁ (w - z) / m₁ - f₂ (w - z) / m₂) = m₁⁻¹ • g₁ - m₂⁻¹ • g₂ := by
    ext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hg₁, hg₂, ← sub_eq_add_neg,
      div_eq_inv_mul]
  have hsub := (k1.const_smul m₁⁻¹).contDiffAt.laplacian_sub (x := w)
    (k2.const_smul m₂⁻¹).contDiffAt
  have e₁ : Δ (m₁⁻¹ • g₁) w = m₁⁻¹ • Δ g₁ w :=
    InnerProductSpace.laplacian_smul _ k1.contDiffAt
  have e₂ : Δ (m₂⁻¹ • g₂) w = m₂⁻¹ • Δ g₂ w :=
    InnerProductSpace.laplacian_smul _ k2.contDiffAt
  rw [h]
  refine hsub.trans ?_
  change Δ (m₁⁻¹ • g₁) w - Δ (m₂⁻¹ • g₂) w = _
  rw [e₁, e₂, hg₁, hg₂, TauCeti.laplacian_comp_add_right, TauCeti.laplacian_comp_add_right]
  simp only [← sub_eq_add_neg, smul_eq_mul, div_eq_inv_mul]

private theorem laplacian_test {z : Cn (n + 2)} {c₁ ρ₁ c₂ ρ₂ : ℝ} (hc₁ : 0 ≤ c₁) (hρ₁ : 0 ≤ ρ₁)
    (hc₂ : 0 ≤ c₂) (hρ₂ : 0 ≤ ρ₂) (w : Cn (n + 2)) :
    Δ (test (n + 2) z c₁ ρ₁ c₂ ρ₂) w = -(kappa (n + 2)) *
      (bump (n + 2) c₁ ρ₁ (w - z) / (∫ y, bump (n + 2) c₁ ρ₁ y) -
        bump (n + 2) c₂ ρ₂ (w - z) / (∫ y, bump (n + 2) c₂ ρ₂ y)) := by
  have h1 : ContDiff ℝ 2 (potential (n + 2) c₁ ρ₁) :=
    (contDiff_potential hc₁ hρ₁).of_le (WithTop.coe_le_coe.2 le_top)
  have h2 : ContDiff ℝ 2 (potential (n + 2) c₂ ρ₂) :=
    (contDiff_potential hc₂ hρ₂).of_le (WithTop.coe_le_coe.2 le_top)
  unfold test
  rw [laplacian_sub_div h1 h2, laplacian_potential hc₁ hρ₁, laplacian_potential hc₂ hρ₂]
  ring

/-- The trace formula for the test function `χ`. -/
private theorem integral_test {T : Cn (n + 2) → ℂ} (hT : IsDefining T) {z : Cn (n + 2)}
    {R c₁ ρ₁ c₂ ρ₂ r : ℝ} (hc₁ : 0 < c₁) (hρ₁ : 0 < ρ₁) (hc₂ : 0 < c₂) (hρ₂ : 0 < ρ₂)
    (h₁ : ρ₁ ≤ r) (h₂ : ρ₂ ≤ r) (h₁R : ρ₁ < R) (h0 : ∀ x ∈ ball z R, T x ≠ 0) :
    ∫ ζ, test (n + 2) z c₁ ρ₁ c₂ ρ₂ ζ ∂surfaceArea T =
      -(kappa (n + 2) / (2 * Real.pi)) * (Real.log ‖T z‖ -
        (∫ y, bump (n + 2) c₂ ρ₂ y * Real.log ‖T (z + y)‖) /
          ∫ y, bump (n + 2) c₂ ρ₂ y) := by
  have hT0 : ∃ x, T x ≠ 0 := ⟨z, h0 z (mem_ball_self (hρ₁.trans h₁R))⟩
  have hint {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) :
      Integrable fun y ↦ bump (n + 2) c ρ y * Real.log ‖T (z + y)‖ := by
    have h : LocallyIntegrable fun y ↦ Real.log ‖T (z + y)‖ := by
      have h5 := (measurePreserving_add_left (volume : Measure (Cn (n + 2))) z).map_eq
      have h4 := locallyIntegrable_log_norm hT.differentiable hT0
      rw [← h5] at h4
      exact (locallyIntegrable_map_homeomorph (Homeomorph.addLeft z)).1 h4
    exact h.integrable_smul_left_of_hasCompactSupport (contDiff_bump c ρ).continuous
      (hasCompactSupport_bump hc hρ)
  have h := integral_log_mul_laplacian hT
    (isTest_test (z := z) (r := r) hc₁ hρ₁ hc₂ hρ₂ h₁ h₂)
  have hL : ∫ x, Real.log ‖T x‖ * Δ (test (n + 2) z c₁ ρ₁ c₂ ρ₂) x = -(kappa (n + 2)) *
      ((∫ y, bump (n + 2) c₁ ρ₁ y * Real.log ‖T (z + y)‖) / (∫ y, bump (n + 2) c₁ ρ₁ y) -
        (∫ y, bump (n + 2) c₂ ρ₂ y * Real.log ‖T (z + y)‖) /
          ∫ y, bump (n + 2) c₂ ρ₂ y) := by
    rw [← integral_add_left_eq_self _ z, ← integral_div, ← integral_div,
      ← integral_sub ((hint hc₁.le hρ₁.le).div_const _) ((hint hc₂.le hρ₂.le).div_const _),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [laplacian_test hc₁.le hρ₁.le hc₂.le hρ₂.le, add_sub_cancel_left]
    ring
  rw [hL, integral_bump_mul_log hT.differentiable hc₁.le hρ₁.le h₁R h0,
    mul_div_cancel_left₀ _ (integral_bump_pos hc₁ hρ₁).ne'] at h
  have := Real.pi_ne_zero
  field_simp
  linear_combination -h

/-! ### The limit `h₂ → 1_{B(0, r)}` -/

private theorem tendsto_bump (r : ℝ) (hr : 0 ≤ r) (y : Cn N) :
    Tendsto (fun k : ℕ ↦ bump N (k + 1) r y) atTop
      (𝓝 ((ball (0 : Cn N) r).indicator (fun _ ↦ 1) y)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases hy : ‖y‖ < r
  · have h : 0 < r ^ 2 - ‖y‖ ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero)
    have ht : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * (r ^ 2 - ‖y‖ ^ 2)) atTop atTop :=
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const h
    filter_upwards [ht.eventually_ge_atTop 1] with k hk
    rw [indicator_of_mem (mem_ball_zero_iff.2 hy), bump, Real.smoothTransition.one_of_one_le hk]
  · refine .of_forall fun k ↦ ?_
    dsimp only
    rw [indicator_of_notMem (mt mem_ball_zero_iff.1 hy),
      bump_eq_zero (by positivity) hr (not_lt.1 hy)]

private theorem norm_bump_le (c ρ : ℝ) (y : Cn N) : ‖bump N c ρ y‖ ≤ 1 := by
  rw [bump, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem tendsto_integral_bump_mul {r : ℝ} (hr : 0 < r) {f : Cn N → ℝ}
    (hf : IntegrableOn f (ball 0 r)) :
    Tendsto (fun k : ℕ ↦ ∫ y, bump N (k + 1) r y * f y) atTop (𝓝 (∫ y in ball 0 r, f y)) := by
  rw [← integral_indicator measurableSet_ball]
  have hb (k : ℕ) : (fun y ↦ bump N (k + 1) r y * f y) =
      fun y ↦ bump N (k + 1) r y * (ball 0 r).indicator f y := by
    ext y
    by_cases hy : y ∈ ball (0 : Cn N) r
    · rw [indicator_of_mem hy]
    · rw [bump_eq_zero (by positivity) hr.le (not_lt.1 (mt mem_ball_zero_iff.2 hy)), zero_mul,
        zero_mul]
  simp_rw [hb]
  have hfi := hf.integrable_indicator measurableSet_ball
  refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖(ball 0 r).indicator f y‖)
    (fun k ↦ (contDiff_bump _ r).continuous.aestronglyMeasurable.mul hfi.aestronglyMeasurable)
    hfi.norm (fun k ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_bump_le _ _ _)
  · have h := (tendsto_bump r hr.le y).mul_const ((ball 0 r).indicator f y)
    have he : (ball (0 : Cn N) r).indicator (fun _ ↦ (1 : ℝ)) y * (ball 0 r).indicator f y =
        (ball 0 r).indicator f y := by
      by_cases hy : y ∈ ball (0 : Cn N) r <;> simp [hy]
    rwa [he] at h

private theorem tendsto_mean_bump {r : ℝ} (hr : 0 < r) {f : Cn N → ℝ}
    (hf : IntegrableOn f (ball 0 r)) :
    Tendsto (fun k : ℕ ↦ (∫ y, bump N (k + 1) r y * f y) / ∫ y, bump N (k + 1) r y) atTop
      (𝓝 ((∫ y in ball 0 r, f y) / volume.real (ball (0 : Cn N) r))) := by
  have h := tendsto_integral_bump_mul (N := N) hr (f := fun _ ↦ 1)
    (integrableOn_const measure_ball_lt_top.ne)
  simp only [mul_one, setIntegral_const, smul_eq_mul] at h
  exact (tendsto_integral_bump_mul hr hf).div h
    (ENNReal.toReal_pos (measure_ball_pos volume (0 : Cn N) hr).ne' measure_ball_lt_top.ne).ne'

private theorem setAverage_translate (f : Cn N → ℝ) (z : Cn N) (r : ℝ) :
    ⨍ x in ball z r, f x = (∫ y in ball 0 r, f (z + y)) / volume.real (ball (0 : Cn N) r) := by
  have hv : volume.real (ball z r) = volume.real (ball (0 : Cn N) r) := by
    simp only [measureReal_def, Measure.addHaar_ball_center]
  have h1 := (measurePreserving_add_left (volume : Measure (Cn N)) z).setIntegral_preimage_emb
    (measurableEmbedding_addLeft z) f (ball z r)
  have e1 : (fun y ↦ z + y) ⁻¹' ball z r = ball (0 : Cn N) r := by
    rw [preimage_add_ball, sub_self]
  rw [e1] at h1
  rw [setAverage_eq, smul_eq_mul, hv, h1, div_eq_inv_mul]

/-- The normalised potentials of the second mass are bounded near the ball, uniformly. -/
private theorem exists_potential_le (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, ∀ k : ℕ, ∀ x : Cn (n + 2), ‖x‖ ≤ r →
      ‖potential (n + 2) (k + 1) r x / ∫ y, bump (n + 2) (k + 1) r y‖ ≤ C := by
  have hI : IntegrableOn (kernel (n + 2)) (ball 0 (2 * r)) :=
    ((locallyIntegrable_kernel n).integrableOn_isCompact
      (isCompact_closedBall 0 (2 * r))).mono_set ball_subset_closedBall
  have hk0 (x : Cn (n + 2)) : 0 ≤ kernel (n + 2) x := zpow_nonneg (norm_nonneg _) _
  refine ⟨(∫ y in ball 0 (2 * r), kernel (n + 2) y) / ∫ y, bump (n + 2) 1 r y,
    fun k x hx ↦ ?_⟩
  have hm := integral_bump_pos (N := n + 2) one_pos hr
  have hint (c : ℝ) (hc : 0 ≤ c) : Integrable (bump (n + 2) c r) :=
    (contDiff_bump c r).continuous.integrable_of_hasCompactSupport (hasCompactSupport_bump hc hr.le)
  have hmono : ∫ y, bump (n + 2) 1 r y ≤ ∫ y, bump (n + 2) (k + 1) r y := by
    refine integral_mono (hint 1 zero_le_one) (hint _ (by positivity)) fun y ↦ ?_
    rcases le_total 0 (r ^ 2 - ‖y‖ ^ 2) with h | h
    · exact Real.smoothTransition.monotone
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left k.cast_nonneg) h)
    · rw [bump, Real.smoothTransition.zero_of_nonpos (by rwa [one_mul])]
      exact Real.smoothTransition.nonneg _
  have hp0 : 0 ≤ potential (n + 2) (k + 1) r x :=
    integral_nonneg fun y ↦ mul_nonneg (Real.smoothTransition.nonneg _) (hk0 _)
  have hp : potential (n + 2) (k + 1) r x ≤ ∫ y in ball 0 (2 * r), kernel (n + 2) y := by
    have h1 : potential (n + 2) (k + 1) r x ≤ ∫ y in ball 0 r, kernel (n + 2) (x - y) := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_mono_of_nonneg
        (.of_forall fun y ↦ mul_nonneg (Real.smoothTransition.nonneg _) (hk0 _))
        ((integrableOn_kernel_sub x r 0).integrable_indicator measurableSet_ball)
        (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ ball (0 : Cn (n + 2)) r
      · simp only [indicator_of_mem hy]
        exact mul_le_of_le_one_left (hk0 _) (Real.smoothTransition.le_one _)
      · simp only [indicator_of_notMem hy]
        rw [bump_eq_zero (by positivity) hr.le (not_lt.1 (mt mem_ball_zero_iff.2 hy)), zero_mul]
    have h2 := (volume.measurePreserving_sub_left x).setIntegral_preimage_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding (kernel (n + 2)) (ball x r)
    have e2 : (fun y ↦ x - y) ⁻¹' ball x r = ball (0 : Cn (n + 2)) r := by
      ext y
      simp [dist_eq_norm]
    rw [e2] at h2
    refine h1.trans (h2.trans_le (setIntegral_mono_set hI (.of_forall hk0) ?_))
    refine .of_forall (ball_subset_ball' ?_)
    rw [dist_zero_right]
    linarith
  rw [Real.norm_of_nonneg (div_nonneg hp0 (hm.le.trans hmono))]
  exact div_le_div₀ (integral_nonneg hk0) hp hm hmono

/-! ### Formula (3) -/

/-- The values of the limit `χ = |· - z|^{2-2N} - ⨍_{B(z, r)} |· - x|^{2-2N}` of the test
functions. -/
private theorem tendsto_test {z ζ : Cn (n + 2)} {ρ₁ r : ℝ} (hρ₁ : 0 < ρ₁) (hr : 0 < r)
    (hζ : ρ₁ ≤ ‖ζ - z‖) :
    Tendsto (fun k : ℕ ↦ test (n + 2) z 1 ρ₁ (k + 1) r ζ) atTop
      (𝓝 (-newtonDifference r z ζ)) := by
  have h1 (k : ℕ) : test (n + 2) z 1 ρ₁ (k + 1) r ζ = kernel (n + 2) (ζ - z) -
      (∫ y, bump (n + 2) (k + 1) r y * kernel (n + 2) (ζ - z - y)) /
        ∫ y, bump (n + 2) (k + 1) r y := by
    rw [test, potential_of_le zero_le_one hρ₁.le hζ,
      mul_div_cancel_left₀ _ (integral_bump_pos one_pos hρ₁).ne']
    rfl
  have h2 := tendsto_mean_bump (N := n + 2) hr (integrableOn_kernel_sub (ζ - z) r 0)
  have h3 : -newtonDifference r z ζ = kernel (n + 2) (ζ - z) -
      (∫ y in ball 0 r, kernel (n + 2) (ζ - z - y)) / volume.real (ball (0 : Cn (n + 2)) r) := by
    have e : ⨍ x in ball z r, ‖ζ - x‖ ^ (2 - 2 * (n + 2 : ℕ) : ℤ) =
        (∫ y in ball 0 r, kernel (n + 2) (ζ - z - y)) /
          volume.real (ball (0 : Cn (n + 2)) r) := by
      rw [setAverage_translate]
      simp only [sub_add_eq_sub_sub, kernel]
    rw [newtonDifference, e, norm_sub_rev, kernel]
    ring
  rw [h3]
  simp_rw [h1]
  exact h2.const_sub _

private theorem newtonDifference_eq (r : ℝ) (z ζ : Cn (n + 2)) (hr : 0 < r) :
    newtonDifference r z ζ = -kernel (n + 2) (ζ - z) +
      (∫ x in ball z r, kernel (n + 2) (ζ - x)) / volume.real (ball z r) ∧
      0 < volume.real (ball z r) := by
  refine ⟨?_, ENNReal.toReal_pos (measure_ball_pos volume z hr).ne' measure_ball_lt_top.ne⟩
  rw [newtonDifference, setAverage_eq, smul_eq_mul, div_eq_inv_mul, kernel, norm_sub_rev]
  rfl

private theorem newtonDifference_eq_zero {r : ℝ} (hr : 0 < r) {z ζ : Cn (n + 2)}
    (h : r ≤ ‖ζ - z‖) : newtonDifference r z ζ = 0 := by
  obtain ⟨he, hv⟩ := newtonDifference_eq r z ζ hr
  rw [he, setIntegral_kernel_of_le h, mul_div_cancel_left₀ _ hv.ne', neg_add_cancel]

private theorem newtonDifference_nonpos {r : ℝ} (hr : 0 < r) {z ζ : Cn (n + 2)} (h : ζ ≠ z) :
    newtonDifference r z ζ ≤ 0 := by
  rcases le_or_gt r ‖ζ - z‖ with h1 | h1
  · exact (newtonDifference_eq_zero hr h1).le
  obtain ⟨he, hv⟩ := newtonDifference_eq r z ζ hr
  rw [he, neg_add_nonpos_iff, div_le_iff₀' hv]
  exact (setIntegral_kernel_lt h h1).le

private theorem norm_test_le {z ζ : Cn (n + 2)} {ρ₁ r C : ℝ} (hr : 0 < r) (hρ₁ : 0 < ρ₁)
    (hC : ∀ k : ℕ, ∀ x : Cn (n + 2), ‖x‖ ≤ r →
      ‖potential (n + 2) (k + 1) r x / ∫ y, bump (n + 2) (k + 1) r y‖ ≤ C)
    (k : ℕ) (hζ : ρ₁ ≤ ‖ζ - z‖) :
    ‖test (n + 2) z 1 ρ₁ (k + 1) r ζ‖ ≤ (closedBall z r).indicator
      (fun _ ↦ ρ₁ ^ (2 - 2 * (n + 2 : ℕ) : ℤ) + C) ζ := by
  have h1 : potential (n + 2) 1 ρ₁ (ζ - z) / (∫ y, bump (n + 2) 1 ρ₁ y) =
      kernel (n + 2) (ζ - z) := by
    rw [potential_of_le zero_le_one hρ₁.le hζ,
      mul_div_cancel_left₀ _ (integral_bump_pos one_pos hρ₁).ne']
  by_cases h : ζ ∈ closedBall z r
  · rw [indicator_of_mem h, test, h1]
    rw [mem_closedBall, dist_eq_norm] at h
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hC k _ h))
    rw [kernel, Real.norm_of_nonneg (zpow_nonneg (norm_nonneg _) _)]
    have hle : (2 - 2 * (n + 2 : ℕ) : ℤ) ≤ 0 := by lia
    obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hle
    rw [hm, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hρ₁ _) (pow_le_pow_left₀ hρ₁.le hζ _)
  · rw [indicator_of_notMem h]
    have h2 : r ≤ ‖ζ - z‖ := by
      rw [mem_closedBall, dist_eq_norm, not_le] at h
      exact h.le
    rw [test, h1, potential_of_le (by positivity) hr.le h2,
      mul_div_cancel_left₀ _ (integral_bump_pos (by positivity) hr).ne', sub_self, norm_zero]

/-- The limit of the trace formula: integrability and formula (3). -/
private theorem integral_newtonDifference {T : Cn (n + 2) → ℂ} (hT : IsDefining T)
    {z : Cn (n + 2)} {r ρ₁ R : ℝ} (hr : 0 < r) (hρ₁ : 0 < ρ₁) (h₁ : ρ₁ ≤ r) (h₁R : ρ₁ < R)
    (h0 : ∀ x ∈ ball z R, T x ≠ 0) :
    Integrable (newtonDifference r z) (surfaceArea T) ∧
      ∫ ζ, newtonDifference r z ζ ∂surfaceArea T = kappa (n + 2) / (2 * Real.pi) *
        (Real.log ‖T z‖ - ⨍ x in ball z r, Real.log ‖T x‖) := by
  have := isLocallyFiniteMeasure_surfaceArea hT
  have hfar : ∀ᵐ ζ ∂surfaceArea T, ρ₁ ≤ ‖ζ - z‖ := by
    filter_upwards [ae_restrict_mem hT.isClosed_zeroSet.measurableSet] with ζ hζ
    by_contra h
    exact h0 ζ (by rw [mem_ball, dist_eq_norm]; exact (not_le.1 h).trans h₁R) hζ
  obtain ⟨C, hC⟩ := exists_potential_le n hr
  set b : Cn (n + 2) → ℝ := (closedBall z r).indicator fun _ ↦ ρ₁ ^ (2 - 2 * (n + 2 : ℕ) : ℤ) + C
  have hbi : Integrable b (surfaceArea T) :=
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hχ (k : ℕ) := isTest_test (n := n) (z := z) (r := r) one_pos hρ₁
    (c₂ := (k : ℝ) + 1) (by positivity) hr h₁ le_rfl
  have hm (k : ℕ) : AEStronglyMeasurable (test (n + 2) z 1 ρ₁ (k + 1) r) (surfaceArea T) :=
    (hχ k).contDiff.continuous.aestronglyMeasurable
  have hle (k : ℕ) : ∀ᵐ ζ ∂surfaceArea T, ‖test (n + 2) z 1 ρ₁ (k + 1) r ζ‖ ≤ b ζ := by
    filter_upwards [hfar] with ζ hζ
    exact norm_test_le hr hρ₁ hC k hζ
  have hlim : ∀ᵐ ζ ∂surfaceArea T, Tendsto (fun k : ℕ ↦ test (n + 2) z 1 ρ₁ (k + 1) r ζ) atTop
      (𝓝 (-newtonDifference r z ζ)) := hfar.mono fun ζ hζ ↦ tendsto_test hρ₁ hr hζ
  have hint : Integrable (fun ζ ↦ -newtonDifference r z ζ) (surfaceArea T) := by
    refine hbi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hlim) ?_
    filter_upwards [hlim, ae_all_iff.2 hle] with ζ h1 h2
    exact le_of_tendsto' h1.norm h2
  refine ⟨by simpa using hint.fun_neg, ?_⟩
  have hA := tendsto_integral_of_dominated_convergence b hm hbi hle hlim
  have hlog : IntegrableOn (fun y ↦ Real.log ‖T (z + y)‖) (ball 0 r) := by
    have h5 := (measurePreserving_add_left (volume : Measure (Cn (n + 2))) z).map_eq
    have h4 := locallyIntegrable_log_norm hT.differentiable
      ⟨z, h0 z (mem_ball_self (hρ₁.trans h₁R))⟩
    rw [← h5] at h4
    exact (((locallyIntegrable_map_homeomorph (Homeomorph.addLeft z)).1 h4).integrableOn_isCompact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hB := ((tendsto_mean_bump (N := n + 2) hr hlog).const_sub (Real.log ‖T z‖)).const_mul
    (-(kappa (n + 2) / (2 * Real.pi)))
  have h := tendsto_nhds_unique (hA.congr fun k : ℕ ↦ integral_test hT one_pos hρ₁
    (c₂ := (k : ℝ) + 1) (by positivity) hr h₁ le_rfl h₁R h0) hB
  rw [integral_neg, ← setAverage_translate (fun x ↦ Real.log ‖T x‖)] at h
  linear_combination -h

variable {T : Cn (n + 2) → ℂ}

/-- **Formula (3) and the first formula of Proposition 4.1**, in `ℂⁿ⁺²`: the singularity `s_r(z)`,
defined as an integral over `W ∩ B(z, r)` of the Newton potential minus its average, is
`log |T(z)|` minus the average of `log |T|` on `B(z, r)`. The constant is
`π c(n+2) (n+1)! 2^{n+1} = n! / (2 π^{n+1})`. -/
theorem prop41 (hT : IsDefining T) {z : Cn (n + 2)} (hz : T z ≠ 0) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (newtonDifference r z) (ball z r) (surfaceArea T) ∧
    (∀ ζ ≠ z, newtonDifference r z ζ ≤ 0) ∧
    n.factorial / (2 * Real.pi ^ (n + 1)) *
        ∫ ζ in ball z r, newtonDifference r z ζ ∂surfaceArea T =
      Real.log ‖T z‖ - ⨍ x in ball z r, Real.log ‖T x‖ := by
  obtain ⟨R, hR, h0⟩ := Metric.eventually_nhds_iff_ball.1
    (hT.differentiable.continuous.continuousAt.eventually_ne hz)
  set ρ₁ := min (R / 2) r
  have hρ₁ : 0 < ρ₁ := lt_min (by positivity) hr
  obtain ⟨hint, heq⟩ := integral_newtonDifference hT hr hρ₁ (min_le_right _ _)
    ((min_le_left _ _).trans_lt (half_lt_self hR)) h0
  refine ⟨hint.integrableOn, fun ζ hζ ↦ newtonDifference_nonpos hr hζ, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ ↦
    newtonDifference_eq_zero hr (by rwa [mem_ball, dist_eq_norm, not_lt] at hζ), heq, kappa_eq,
    pow_succ Real.pi (n + 1)]
  have := Real.pi_ne_zero
  have : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  field_simp
  ring

end FH
