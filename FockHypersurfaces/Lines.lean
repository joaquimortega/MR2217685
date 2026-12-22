/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Sampling
public import TauCeti.Analysis.Complex.PrescribedZeros
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian

/-!
# Families of parallel lines, and sequences in the plane

See `blueprint/M19_Lines.md`. The hypersurface `{x ; x 0 ∈ Γ}` is a discrete set for `n = 1` and
`Γ × ℂ` for `n = 2`.

## Implementation notes

The Lelong–Poincaré formula in the plane is obtained by dividing out the finitely many zeros of `σ`
on the support of the test function; `-Δ((2π)⁻¹ log|z|) = δ` is taken from Tau Ceti.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- A uniformly separated set is closed, and every point has a neighbourhood meeting it at most
at this point. -/
theorem IsSeparated.eventually_notMem {δ : ℝ} {Γ : Set ℂ} (hΓ : IsSeparated δ Γ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, w ∉ Γ := by
  by_cases h : ∃ γ ∈ Γ, dist γ z < δ / 2
  · obtain ⟨γ, hγ, hγz⟩ := h
    have h1 : ∀ᶠ w in 𝓝[≠] z, w ≠ γ := by
      rcases eq_or_ne γ z with rfl | hne
      · exact eventually_mem_nhdsWithin
      · exact eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hne.symm)
    have h2 : ∀ᶠ w in 𝓝[≠] z, dist w z < δ / 2 :=
      eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds z (half_pos hΓ.1))
    filter_upwards [h1, h2] with w hw1 hw2 hw
    have h3 := hΓ.2 w hw γ hγ hw1
    have h4 := dist_triangle_right w γ z
    linarith
  · have h2 : ∀ᶠ w in 𝓝[≠] z, dist w z < δ / 2 :=
      eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds z (half_pos hΓ.1))
    filter_upwards [h2] with w hw hwΓ
    exact h ⟨w, hwΓ, hw⟩

/-- A separated set is closed. -/
theorem IsSeparated.isClosed {δ : ℝ} {Γ : Set ℂ} (hΓ : IsSeparated δ Γ) : IsClosed Γ := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz ↦ ?_)
  have h := eventually_nhdsWithin_iff.1 (hΓ.eventually_notMem z)
  filter_upwards [h] with w hw
  rcases eq_or_ne w z with rfl | hne
  · exact hz
  · exact hw hne

/-- A uniformly separated set meets every compact set in a finite set. -/
theorem IsSeparated.finite_inter {δ : ℝ} {Γ K : Set ℂ} (hΓ : IsSeparated δ Γ) (hK : IsCompact K) :
    (Γ ∩ K).Finite := by
  by_contra h
  obtain ⟨z, -, hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h hK inter_subset_right
  rw [accPt_iff_frequently_nhdsNE] at hz
  exact hz ((hΓ.eventually_notMem z).mono fun w hw h ↦ hw h.1)

/-- A separated set in the plane is countable. -/
theorem IsSeparated.countable {δ : ℝ} {Γ : Set ℂ} (hΓ : IsSeparated δ Γ) : Γ.Countable := by
  have : Γ = ⋃ k : ℕ, Γ ∩ closedBall 0 k := by
    rw [← inter_iUnion, iUnion_closedBall_nat, inter_univ]
  rw [this]
  exact countable_iUnion fun k ↦ (hΓ.finite_inter (isCompact_closedBall _ _)).countable

/-- A uniformly separated set is the zero set of an entire function with simple zeros. -/
theorem exists_entire_zeros {δ : ℝ} {Γ : Set ℂ} (hΓ : IsSeparated δ Γ) :
    ∃ σ : ℂ → ℂ, Differentiable ℂ σ ∧ (∀ z, σ z = 0 ↔ z ∈ Γ) ∧ ∀ z ∈ Γ, deriv σ z ≠ 0 := by
  classical
  let m : Function.locallyFinsuppWithin (univ : Set ℂ) ℕ :=
    { toFun := Γ.indicator fun _ ↦ (1 : ℕ)
      supportWithinDomain' := subset_univ _
      supportLocallyFiniteWithinDomain' := fun z _ ↦ by
        refine ⟨closedBall z 1, closedBall_mem_nhds z one_pos, ?_⟩
        refine (hΓ.finite_inter (isCompact_closedBall z 1)).subset fun w hw ↦ ⟨?_, hw.1⟩
        exact mem_of_indicator_ne_zero hw.2 }
  obtain ⟨σ, hσ, hord⟩ := TauCeti.exists_holomorphic_with_zero_orders isOpen_univ m
  have hσ' : Differentiable ℂ σ := differentiableOn_univ.1 hσ
  have hm (z : ℂ) : analyticOrderAt σ z = (m z : ℕ∞) := hord z (mem_univ z)
  have hm1 (z : ℂ) (hz : z ∈ Γ) : m z = 1 :=
    show Γ.indicator (fun _ ↦ (1 : ℕ)) z = 1 from indicator_of_mem hz _
  have hm0 (z : ℂ) (hz : z ∉ Γ) : m z = 0 :=
    show Γ.indicator (fun _ ↦ (1 : ℕ)) z = 0 from indicator_of_notMem hz _
  refine ⟨σ, hσ', fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩, fun z hz ↦ ?_⟩
  · by_contra h
    have h1 := hm z
    rw [hm0 z h, Nat.cast_zero, (hσ'.analyticAt z).analyticOrderAt_eq_zero] at h1
    exact h1 hz
  · have h1 := hm z
    rw [hm1 z hz, Nat.cast_one] at h1
    exact apply_eq_zero_of_analyticOrderAt_ne_zero (by rw [h1]; exact one_ne_zero)
  · have h1 := hm z
    rw [hm1 z hz, Nat.cast_one] at h1
    have h0 : σ z = 0 :=
      apply_eq_zero_of_analyticOrderAt_ne_zero (by rw [h1]; exact one_ne_zero)
    have h2 := (hσ'.analyticAt z).analyticOrderAt_deriv_add_one
    simp only [h0, sub_zero] at h2
    rw [h1] at h2
    have h3 : analyticOrderAt (deriv σ) z = 0 := by
      have := (ENat.add_left_injective_of_ne_top ENat.one_ne_top) (h2.trans (zero_add 1).symm)
      exact this
    exact (hσ'.analyticAt z).deriv.analyticOrderAt_eq_zero.1 h3

variable {σ : ℂ → ℂ} {Γ : Set ℂ}

private theorem differentiable_coord (hσ : Differentiable ℂ σ) :
    Differentiable ℂ (fun x : Cn (n + 1) ↦ σ (x 0)) :=
  hσ.comp (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (n + 1))).differentiable

private theorem fderiv_coord_apply (hσ : Differentiable ℂ σ) (x v : Cn (n + 1)) :
    fderiv ℂ (fun x : Cn (n + 1) ↦ σ (x 0)) x v = v 0 * deriv σ (x 0) := by
  have h : HasFDerivAt (fun x : Cn (n + 1) ↦ σ (x 0))
      ((fderiv ℂ σ (x 0)).comp (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (n + 1)))) x :=
    (hσ (x 0)).hasFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (n + 1))).hasFDerivAt
  rw [h.fderiv]
  simp [fderiv_eq_smul_deriv]

/-- If `σ` has simple zeros at the points of `Γ`, then `x ↦ σ (x 0)` defines the hypersurface
`{x ; x 0 ∈ Γ}`. -/
theorem isDefining_coord (hσ : Differentiable ℂ σ) (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ)
    (h1 : ∀ z ∈ Γ, deriv σ z ≠ 0) : IsDefining (fun x : Cn (n + 1) ↦ σ (x 0)) := by
  refine ⟨differentiable_coord hσ, fun x hx h ↦ ?_⟩
  have h2 := fderiv_coord_apply (n := n) hσ x (EuclideanSpace.single 0 1)
  rw [h] at h2
  simp only [zero_apply, PiLp.single_apply, ↓reduceIte, one_mul] at h2
  exact h1 _ ((h0 _).1 hx) h2.symm

/-- If `Γ` is `δ`-separated, then `{x ; x 0 ∈ Γ}` is uniformly flat with constant `δ / 2`. -/
theorem isUniformlyFlat_coord {δ : ℝ} (hΓ : IsSeparated δ Γ) (hσ : Differentiable ℂ σ)
    (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ) :
    IsUniformlyFlat (δ / 2) (fun x : Cn (n + 1) ↦ σ (x 0)) := by
  refine ⟨half_pos hΓ.1, fun w₁ hw₁ w₂ hw₂ ν₁ hν₁ ν₂ hν₂ h₁ h₂ h ↦ ?_⟩
  have hperp (w ν : Cn (n + 1))
      (hν : ν ∈ (fderiv ℂ (fun x : Cn (n + 1) ↦ σ (x 0)) w).toLinearMap.kerᗮ)
      (i : Fin (n + 1)) (hi : i ≠ 0) : ν i = 0 := by
    have hk : EuclideanSpace.single i (1 : ℂ) ∈
        (fderiv ℂ (fun x : Cn (n + 1) ↦ σ (x 0)) w).toLinearMap.ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, fderiv_coord_apply hσ]
      simp [hi.symm]
    have := Submodule.inner_right_of_mem_orthogonal hk hν
    simpa [PiLp.inner_apply, PiLp.single_apply, apply_ite] using this
  have h0' : w₁ 0 = w₂ 0 := by
    by_contra hne
    have h3 := hΓ.2 _ ((h0 _).1 hw₁) _ ((h0 _).1 hw₂) hne
    have h4 : w₁ 0 + ν₁ 0 = w₂ 0 + ν₂ 0 := by
      simpa using congrArg (fun x : Cn (n + 1) ↦ x 0) h
    have h5 : dist (w₁ 0) (w₂ 0) ≤ ‖ν₁‖ + ‖ν₂‖ := by
      rw [dist_eq_norm, show w₁ 0 - w₂ 0 = ν₂ 0 - ν₁ 0 by linear_combination h4, add_comm ‖ν₁‖]
      exact (norm_sub_le _ _).trans
        (add_le_add (PiLp.norm_apply_le ν₂ 0) (PiLp.norm_apply_le ν₁ 0))
    linarith
  ext i
  rcases eq_or_ne i 0 with rfl | hi
  · exact h0'
  have h4 : w₁ i + ν₁ i = w₂ i + ν₂ i := by
    simpa using congrArg (fun x : Cn (n + 1) ↦ x i) h
  rwa [hperp w₁ ν₁ hν₁ i hi, hperp w₂ ν₂ hν₂ i hi, add_zero, add_zero] at h4

private def cnOne : ℂ ≃ₗᵢ[ℝ] Cn 1 :=
  { (OrthonormalBasis.singleton (Fin 1) ℂ).repr.toLinearEquiv.restrictScalars ℝ with
    norm_map' := (OrthonormalBasis.singleton (Fin 1) ℂ).repr.norm_map }

private theorem cnOne_apply (z : ℂ) : cnOne z = !₂[z] := by
  ext i
  rw [Subsingleton.elim i 0]
  exact OrthonormalBasis.singleton_repr z 0

/-- The identification of `ℂ` with `ℂ¹` preserves Lebesgue measure. -/
theorem measurePreserving_cn_one : MeasurePreserving (fun z : ℂ ↦ (!₂[z] : Cn 1)) := by
  rw [← funext cnOne_apply]
  exact cnOne.measurePreserving

/-- The identification of `ℂ` with `ℂ¹` is a measurable embedding. -/
theorem measurableEmbedding_cn_one :
    MeasurableEmbedding (fun z : ℂ ↦ (!₂[z] : Cn 1)) := by
  rw [← funext cnOne_apply]
  exact cnOne.toHomeomorph.measurableEmbedding

/-- Divide out finitely many simple zeros of an entire function. -/
private theorem exists_eq_prod_mul (hσ : Differentiable ℂ σ) (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ)
    (h1 : ∀ z ∈ Γ, deriv σ z ≠ 0) (s : Finset ℂ) (hs : ↑s ⊆ Γ) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ (∀ z, σ z = (∏ a ∈ s, (z - a)) * h z) ∧
      ∀ z, h z = 0 → z ∈ Γ ∧ z ∉ s := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨σ, hσ, by simp, fun z hz ↦ ⟨(h0 z).1 hz, Finset.notMem_empty z⟩⟩
  | insert a s ha ih =>
    rw [Finset.coe_insert, insert_subset_iff] at hs
    obtain ⟨h, hh, heq, hz⟩ := ih hs.2
    have hprod : (∏ b ∈ s, (a - b)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun b hb ↦ sub_ne_zero.2 fun hab ↦ ha (hab ▸ hb)
    have hha : h a = 0 := by
      have h2 := heq a
      rw [(h0 a).2 hs.1, eq_comm, mul_eq_zero] at h2
      exact h2.resolve_left hprod
    have hfac (z : ℂ) : h z = (z - a) * dslope h a z := by
      have := sub_smul_dslope h a z
      rw [hha, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hd : Differentiable ℂ (dslope h a) := differentiableOn_univ.1
      ((Complex.differentiableOn_dslope univ_mem).2 hh.differentiableOn)
    refine ⟨dslope h a, hd, fun z ↦ ?_, fun z hz0 ↦ ?_⟩
    · rw [heq z, hfac z, Finset.prod_insert ha]
      ring
    have hz' := hz z (by rw [hfac z, hz0, mul_zero])
    refine ⟨hz'.1, fun hmem ↦ ?_⟩
    rcases Finset.mem_insert.1 hmem with rfl | hmem
    swap
    · exact hz'.2 hmem
    refine h1 z hs.1 ?_
    have hP : Differentiable ℂ fun w : ℂ ↦ ∏ b ∈ s, (w - b) :=
      Differentiable.fun_finsetProd fun b _ ↦ differentiable_id.sub_const b
    have hdh : deriv h z = 0 := by
      rw [← dslope_same h z]
      exact hz0
    rw [show σ = fun w ↦ (∏ b ∈ s, (w - b)) * h w from funext heq,
      deriv_fun_mul (hP z) (hh z), hha, hdh, mul_zero, mul_zero, add_zero]

/-- The Laplacian of the restriction of `χ` to the line through `a` in the direction of the
`i`-th basis vector is `4` times the Levi form of `χ` in this direction. -/
private theorem laplacian_comp_single {χ : Cn n → ℝ} (hχ : ContDiff ℝ 2 χ) (a : Cn n)
    (i : Fin n) (z : ℂ) :
    Laplacian.laplacian (fun w : ℂ ↦ χ (a + EuclideanSpace.single i w)) z =
      4 * levi χ (a + EuclideanSpace.single i z) (EuclideanSpace.single i 1) := by
  set L : ℂ →L[ℝ] Cn n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℂ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ ℂ) i)
  have hL (w : ℂ) : L w = EuclideanSpace.single i w := rfl
  have hg : ContDiff ℝ 2 fun x ↦ χ (a + x) := hχ.comp (contDiff_const.add contDiff_id)
  have h2 (v : ℂ) : iteratedFDeriv ℝ 2 (fun w ↦ χ (a + L w)) z ![v, v] =
      fderiv ℝ (fderiv ℝ χ) (a + L z) (L v) (L v) := by
    have := L.iteratedFDeriv_comp_right (f := fun x ↦ χ (a + x)) hg z (i := 2) le_rfl
    rw [show (fun w ↦ χ (a + L w)) = (fun x ↦ χ (a + x)) ∘ L from rfl, this,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_comp_add_left, iteratedFDeriv_two_apply]
    rfl
  have hI : EuclideanSpace.single i I = I • (EuclideanSpace.single i 1 : Cn n) := by
    ext j
    simp [PiLp.single_apply]
  simp only [← hL]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [h2]
  rw [show L I = I • L 1 from hI, levi]
  ring

private theorem hasCompactSupport_comp_single {χ : Cn n → ℝ} (hχ : HasCompactSupport χ)
    (a : Cn n) (i : Fin n) :
    HasCompactSupport (fun w : ℂ ↦ χ (a + EuclideanSpace.single i w)) := by
  refine HasCompactSupport.intro
    ((hχ.isCompact.image (by fun_prop : Continuous fun x : Cn n ↦ (x - a) i))) fun w hw ↦ ?_
  by_contra h
  exact hw ⟨_, subset_tsupport _ h, by simp⟩

/-- The Laplacian of a compactly supported `C²` function is continuous and supported in the
support of the function. -/
private theorem laplacian_support {g : ℂ → ℝ} (hg2 : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) :
    Continuous (Laplacian.laplacian g) ∧ HasCompactSupport (Laplacian.laplacian g) ∧
      Function.support (Laplacian.laplacian g) ⊆ tsupport g := by
  have hΔ : Continuous (Laplacian.laplacian g) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    have := hg2.continuous_iteratedFDeriv (m := 2) le_rfl
    fun_prop
  have hsub : Function.support (Laplacian.laplacian g) ⊆ tsupport g := fun z hz0 ↦ by
    by_contra hzg
    have := (notMem_tsupport_iff_eventuallyEq.1 hzg)
    rw [Function.mem_support, (InnerProductSpace.laplacian_congr_nhds this).eq_of_nhds] at hz0
    simp [Pi.zero_def] at hz0
  exact ⟨hΔ, HasCompactSupport.intro hgc.isCompact fun z hzg ↦
    Function.notMem_support.1 fun h ↦ hzg (hsub h), hsub⟩

/-- `log |h|` is harmonic where `h` does not vanish. -/
private theorem log_norm_mul_laplacian_of_ne_zero {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    {g : ℂ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hh0 : ∀ z ∈ tsupport g, h z ≠ 0) :
    Integrable (fun z ↦ Real.log ‖h z‖ * Laplacian.laplacian g z) ∧
      ∫ z, Real.log ‖h z‖ * Laplacian.laplacian g z = 0 := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨hΔ, -, hsub⟩ := laplacian_support hg2 hgc
  have hlogh : Integrable fun z ↦ Real.log ‖h z‖ * Laplacian.laplacian g z := by
    have h2 : LocallyIntegrableOn (fun z ↦ Real.log ‖h z‖) {z | h z ≠ 0} :=
      ContinuousOn.locallyIntegrableOn
        (fun z hz0 ↦ (hh z).continuousAt.norm.log (norm_ne_zero_iff.2 hz0) |>.continuousWithinAt)
        (isOpen_ne_fun hh.continuous continuous_const).measurableSet
    have h3 := h2.integrableOn_compact_subset hh0 hgc.isCompact
    have h4 := h3.mul_continuousOn hΔ.continuousOn hgc.isCompact
    refine (integrableOn_iff_integrable_of_support_subset fun z hz0 ↦ ?_).1 h4
    exact hsub (right_ne_zero_of_mul hz0)
  have hzero : ∫ z, Real.log ‖h z‖ * Laplacian.laplacian g z = 0 := by
    set χ : Cn 1 → ℝ := fun x ↦ g (x 0) with hχ
    have hcoord : Continuous fun x : Cn 1 ↦ x 0 :=
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).continuous
    have he (z : ℂ) : (0 : Cn 1) + EuclideanSpace.single 0 z = !₂[z] := by
      ext i
      rw [Subsingleton.elim i 0]
      simp
    have hχsupp : tsupport χ ⊆ (fun z : ℂ ↦ !₂[z]) '' tsupport g := by
      refine closure_minimal (fun x hx ↦ ⟨x 0, subset_tsupport _ hx, ?_⟩)
        (hgc.isCompact.image (by fun_prop)).isClosed
      ext i
      rw [Subsingleton.elim i 0]
      simp
    have hχt : IsTest {x : Cn 1 | h (x 0) ≠ 0} χ := by
      refine ⟨hg.comp (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1) |>.restrictScalars ℝ).contDiff,
        ?_, fun x hx ↦ ?_⟩
      · exact (hgc.isCompact.image (by fun_prop : Continuous fun z : ℂ ↦ !₂[z])).of_isClosed_subset
          (isClosed_tsupport _) hχsupp
      · obtain ⟨z, hzg, rfl⟩ := hχsupp hx
        simpa using hh0 z hzg
    have h2 := integral_log_norm_mul_levi_eq_zero (n := 1) (F := fun x ↦ h (x 0))
      (isOpen_ne_fun (hh.continuous.comp hcoord) continuous_const)
      (differentiable_coord hh).differentiableOn (fun x hx ↦ hx) hχt (EuclideanSpace.single 0 1)
    rw [← measurePreserving_cn_one.integral_comp measurableEmbedding_cn_one] at h2
    have h3 (z : ℂ) : levi χ (!₂[z]) (EuclideanSpace.single 0 1) = Laplacian.laplacian g z / 4 := by
      have hχg : (fun w : ℂ ↦ χ (!₂[w])) = g := by
        ext w
        simp [hχ]
      have := laplacian_comp_single (χ := χ) (hχt.contDiff.of_le (WithTop.coe_le_coe.2 le_top))
        0 0 z
      simp only [he, hχg] at this
      linarith
    simp only [h3, Matrix.cons_val_zero, ← mul_div_assoc] at h2
    rw [integral_div] at h2
    linarith
  exact ⟨hlogh, hzero⟩

/-- The Lelong–Poincaré formula on `ℂ`, tested against the Laplacian. -/
private theorem integral_log_norm_mul_laplacian_eq {δ : ℝ} (hΓ : IsSeparated δ Γ)
    (hσ : Differentiable ℂ σ) (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ) (h1 : ∀ z ∈ Γ, deriv σ z ≠ 0)
    {g : ℂ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) :
    ∫ z, Real.log ‖σ z‖ * Laplacian.laplacian g z =
      2 * Real.pi * ∑' γ : Γ, g γ := by
  classical
  set s : Finset ℂ := (hΓ.finite_inter hgc.isCompact).toFinset with hs
  have hsΓ : ↑s ⊆ Γ := by simp [hs]
  have hg2 : ContDiff ℝ 2 g := hg.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨h, hh, heq, hz⟩ := exists_eq_prod_mul hσ h0 h1 s hsΓ
  have hh0 (z) (hzg : z ∈ tsupport g) : h z ≠ 0 := fun h' ↦ by
    have := hz z h'
    exact this.2 (by simp [hs, this.1, hzg])
  have htsum : ∑' γ : Γ, g γ = ∑ a ∈ s, g a := by
    rw [tsum_subtype Γ g, tsum_eq_sum (s := s)]
    · exact Finset.sum_congr rfl fun a ha ↦ indicator_of_mem (hsΓ ha) g
    · intro a ha
      refine indicator_apply_eq_zero.2 fun haΓ ↦ image_eq_zero_of_notMem_tsupport fun hat ↦ ?_
      exact ha (by simp [hs, haΓ, hat])
  obtain ⟨hΔ, hΔc, -⟩ := laplacian_support hg2 hgc
  have hint (a : ℂ) : Integrable fun z ↦ Real.log ‖z - a‖ * Laplacian.laplacian g z := by
    have h2 : LocallyIntegrable fun z : ℂ ↦ Real.log ‖z - a‖ := by
      have h3 := TauCeti.locallyIntegrable_planarNewtonianKernel
      have h4 : LocallyIntegrable fun z : ℂ ↦ Real.log ‖z‖ := by
        refine (h3.smul (-(2 * Real.pi))).congr (ae_of_all _ fun z ↦ ?_)
        simp only [Pi.smul_apply, TauCeti.planarNewtonianKernel_def, smul_eq_mul]
        field_simp
      have h5 := (measurePreserving_sub_right volume a).map_eq
      rw [← h5] at h4
      exact (locallyIntegrable_map_homeomorph (Homeomorph.subRight a)).1 h4
    exact h2.integrable_smul_right_of_hasCompactSupport hΔ hΔc
  obtain ⟨hlogh, hzero⟩ := log_norm_mul_laplacian_of_ne_zero hh hg hgc hh0
  have hae : (fun z ↦ Real.log ‖σ z‖ * Laplacian.laplacian g z) =ᵐ[volume]
      fun z ↦ (∑ a ∈ s, Real.log ‖z - a‖ * Laplacian.laplacian g z) +
        Real.log ‖h z‖ * Laplacian.laplacian g z := by
    have hfin : ∀ᵐ z : ℂ, z ∉ Γ := by
      have := (hΓ.countable).ae_notMem volume
      exact this
    filter_upwards [hfin] with z hzΓ
    have h2 : h z ≠ 0 := fun h' ↦ hzΓ (hz z h').1
    have h3 (a) (ha : a ∈ s) : ‖z - a‖ ≠ 0 :=
      norm_ne_zero_iff.2 (sub_ne_zero.2 fun h' ↦ hzΓ (h' ▸ hsΓ ha))
    rw [heq z, norm_mul, norm_prod, Real.log_mul (Finset.prod_ne_zero_iff.2 h3)
      (norm_ne_zero_iff.2 h2), Real.log_prod h3, add_mul, Finset.sum_mul]
  rw [integral_congr_ae hae, integral_add (integrable_finsetSum _ fun a _ ↦ hint a) hlogh, hzero,
    add_zero, integral_finsetSum _ fun a _ ↦ hint a, htsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 := TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hg2 hgc a
  have h3 : (fun z ↦ Real.log ‖z - a‖ * Laplacian.laplacian g z) =
      fun z ↦ -(2 * Real.pi) *
        (Laplacian.laplacian g z * TauCeti.planarNewtonianKernel (z - a)) := by
    ext z
    rw [TauCeti.planarNewtonianKernel_def]
    field_simp
  rw [h3, integral_const_mul, h2]
  ring

/-- The Lelong–Poincaré formula in the plane: `∂∂̄ log |σ| = (π/2) ∑_{γ ∈ Γ} δ_γ`. -/
theorem integral_log_norm_mul_levi_one {δ : ℝ} (hΓ : IsSeparated δ Γ)
    (hσ : Differentiable ℂ σ) (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ) (h1 : ∀ z ∈ Γ, deriv σ z ≠ 0)
    {χ : Cn 1 → ℝ} (hχ : IsTest univ χ) (v : Cn 1) :
    ∫ x, Real.log ‖σ (x 0)‖ * levi χ x v = Real.pi / 2 * ‖v‖ ^ 2 * ∑' γ : Γ, χ !₂[(γ : ℂ)] := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have he (z : ℂ) : (0 : Cn 1) + EuclideanSpace.single 0 z = !₂[z] := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  have hv : v = v 0 • (EuclideanSpace.single 0 1 : Cn 1) := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  have hnv : ‖v‖ = ‖v 0‖ := by
    conv_lhs => rw [hv]
    simp [norm_smul]
  set g : ℂ → ℝ := fun z ↦ χ (!₂[z])
  have hge : (fun w : ℂ ↦ χ (0 + EuclideanSpace.single 0 w)) = g := by
    ext w
    rw [he]
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [← hge]
    exact hχ.contDiff.comp (contDiff_const.add
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℂ)).symm.contDiff.comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin 1 ↦ ℂ) 0).contDiff))
  have hgc : HasCompactSupport g := hge ▸ hasCompactSupport_comp_single hχ.hasCompactSupport 0 0
  have hlev (z : ℂ) : levi χ (!₂[z]) v = ‖v‖ ^ 2 * (Laplacian.laplacian g z / 4) := by
    have h2 := laplacian_comp_single hχ2 0 0 z
    rw [hge, he] at h2
    conv_lhs => rw [hv]
    rw [levi_smul hχ2.contDiffAt, hnv, h2]
    ring
  rw [← measurePreserving_cn_one.integral_comp measurableEmbedding_cn_one]
  simp only [hlev, Matrix.cons_val_zero]
  have h3 : (fun z ↦ Real.log ‖σ z‖ * (‖v‖ ^ 2 * (Laplacian.laplacian g z / 4))) =
      fun z ↦ ‖v‖ ^ 2 / 4 * (Real.log ‖σ z‖ * Laplacian.laplacian g z) := by
    ext z
    ring
  rw [h3, integral_const_mul, integral_log_norm_mul_laplacian_eq hΓ hσ h0 h1 hgs hgc]
  ring

/-- The integral over `ℂ` of the derivative of a compactly supported function vanishes. -/
private theorem integral_fderiv_apply_eq_zero {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (a : ℂ) : ∫ z, fderiv ℝ g z a = 0 := by
  have h1 : Integrable fun z ↦ fderiv ℝ g z a :=
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ a)
  have h2 : Integrable g := hg.continuous.integrable_of_hasCompactSupport hc
  have h3 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ℂ ↦ (1 : ℝ)) (g := g) (v := a) (by simp) (by simpa using h1)
    (by simpa using h2) (fun _ _ ↦ differentiableAt_const _)
    (fun x _ ↦ (hg.differentiable one_ne_zero) x)
  simpa using h3

/-- The identification of `ℂ × ℂ` with `ℂ²`. -/
def cnPair (p : ℂ × ℂ) : Cn 2 := !₂[p.1, p.2]

private theorem cnPair_eq (p : ℂ × ℂ) :
    cnPair p = EuclideanSpace.single 0 p.1 + EuclideanSpace.single 1 p.2 := by
  ext i
  fin_cases i <;> simp [cnPair]

private theorem contDiff_cnPair : ContDiff ℝ (⊤ : ℕ∞) cnPair := by
  have h (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ ↦ (EuclideanSpace.single i w : Cn 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℂ)).symm.contDiff.comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℂ) i).contDiff
  rw [funext cnPair_eq]
  exact ((h 0).comp contDiff_fst).add ((h 1).comp contDiff_snd)

private def cnTwo : WithLp 2 (ℂ × ℂ) ≃ₗᵢ[ℝ] Cn 2 where
  toFun p := !₂[p.fst, p.snd]
  invFun x := WithLp.toLp 2 (x 0, x 1)
  left_inv p := rfl
  right_inv x := by
    ext i
    fin_cases i <;> rfl
  map_add' p q := by
    ext i
    fin_cases i <;> rfl
  map_smul' a p := by
    ext i
    fin_cases i <;> rfl
  norm_map' p := by
    change ‖(!₂[p.fst, p.snd] : Cn 2)‖ = ‖p‖
    rw [EuclideanSpace.norm_eq, WithLp.prod_norm_eq_of_L2, Fin.sum_univ_two]
    rfl

/-- `cnPair` preserves the volume. -/
theorem measurePreserving_cnPair : MeasurePreserving cnPair :=
  cnTwo.measurePreserving.comp (WithLp.volume_preserving_toLp (U := ℂ) (V := ℂ))

/-- `cnPair` is a measurable embedding. -/
theorem measurableEmbedding_cnPair : MeasurableEmbedding cnPair :=
  cnTwo.toHomeomorph.measurableEmbedding.comp
    (MeasurableEquiv.toLp 2 (ℂ × ℂ)).measurableEmbedding

private theorem hasCompactSupport_comp_cnPair {E : Type*} [Zero E] {f : Cn 2 → E}
    (hf : HasCompactSupport f) : HasCompactSupport (f ∘ cnPair) := by
  refine HasCompactSupport.intro (hf.isCompact.image
    (by fun_prop : Continuous fun x : Cn 2 ↦ (x 0, x 1))) fun p hp ↦ ?_
  change f (cnPair p) = 0
  refine image_eq_zero_of_notMem_tsupport fun h ↦ hp ⟨_, h, ?_⟩
  simp [cnPair]

/-- The integral over the second variable of a second derivative of a test function, one of whose
directions is the second coordinate, vanishes. -/
private theorem integral_fderiv_fderiv_snd_eq_zero {χ : Cn 2 → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) (z c : ℂ) (u : Cn 2) :
    ∫ ζ, fderiv ℝ (fderiv ℝ χ) (cnPair (z, ζ)) (EuclideanSpace.single 1 c) u = 0 := by
  set g : ℂ → ℝ := fun ζ ↦ fderiv ℝ χ (cnPair (z, ζ)) u
  have h1 : ContDiff ℝ 1 fun x ↦ fderiv ℝ χ x u :=
    (hχ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h2 : ContDiff ℝ 1 g := h1.comp
    ((contDiff_cnPair.comp (contDiff_prodMk_right z)).of_le
      (WithTop.coe_le_coe.2 le_top))
  have h3 : HasCompactSupport g := by
    have h4 := hasCompactSupport_comp_cnPair
      (f := fun x ↦ fderiv ℝ χ x u) (hc.fderiv_apply ℝ u)
    refine HasCompactSupport.intro (h4.isCompact.image continuous_snd) fun ζ hζ ↦ ?_
    by_contra h
    exact hζ ⟨(z, ζ), subset_tsupport _ h, rfl⟩
  have h5 (ζ : ℂ) : fderiv ℝ g ζ c =
      fderiv ℝ (fderiv ℝ χ) (cnPair (z, ζ)) (EuclideanSpace.single 1 c) u := by
    set L : ℂ →L[ℝ] Cn 2 :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℂ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℂ) 1)
    have h6 : HasFDerivAt (fun ζ : ℂ ↦ cnPair (z, ζ)) L ζ := by
      have h7 : (fun ζ : ℂ ↦ cnPair (z, ζ)) = fun ζ ↦ EuclideanSpace.single 0 z + L ζ :=
        funext fun ζ ↦ cnPair_eq (z, ζ)
      rw [h7]
      exact L.hasFDerivAt.const_add _
    have h8 : DifferentiableAt ℝ (fderiv ℝ χ) (cnPair (z, ζ)) :=
      ((hχ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) _
    have h9 := ((h8.hasFDerivAt.clm_apply (hasFDerivAt_const u _)).comp ζ h6).fderiv
    rw [show g = (fun x ↦ fderiv ℝ χ x u) ∘ fun ζ ↦ cnPair (z, ζ) from rfl, h9]
    simp [L]
  simp only [← h5]
  exact integral_fderiv_apply_eq_zero h2 h3 c

/-- After integration in the second variable only the direction of the first variable
contributes to the Levi form. -/
private theorem integral_levi_cnPair {χ : Cn 2 → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) (v : Cn 2) (z : ℂ) :
    ∫ ζ, levi χ (cnPair (z, ζ)) v =
      ‖v 0‖ ^ 2 * ∫ ζ, levi χ (cnPair (z, ζ)) (EuclideanSpace.single 0 1) := by
  set D := fun ζ ↦ fderiv ℝ (fderiv ℝ χ) (cnPair (z, ζ)) with hD
  have hsymm (ζ : ℂ) (a b : Cn 2) : D ζ a b = D ζ b a :=
    (hχ.contDiffAt.isSymmSndFDerivAt (by simp)) a b
  have hint (a b : Cn 2) : Integrable fun ζ ↦ D ζ a b := by
    have h1 : Continuous fun x ↦ fderiv ℝ (fderiv ℝ χ) x a b :=
      (((hχ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).clm_apply continuous_const
    have h2 : HasCompactSupport fun x ↦ fderiv ℝ (fderiv ℝ χ) x a b :=
      (hc.fderiv ℝ).fderiv ℝ |>.comp_left (g := fun L : Cn 2 →L[ℝ] Cn 2 →L[ℝ] ℝ ↦ L a b) rfl
    have h3 := hasCompactSupport_comp_cnPair h2
    refine (h1.comp (contDiff_cnPair.continuous.comp
      (Continuous.prodMk_right z))).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (h3.isCompact.image continuous_snd) fun ζ hζ ↦ ?_
    by_contra h
    exact hζ ⟨(z, ζ), subset_tsupport _ h, rfl⟩
  set a : Cn 2 := EuclideanSpace.single 0 (v 0) with ha
  set b : Cn 2 := EuclideanSpace.single 1 (v 1) with hb
  have hv : v = a + b := by
    ext i
    fin_cases i <;> simp [ha, hb]
  have hIb : I • b = EuclideanSpace.single 1 (I * v 1) := by
    ext i
    fin_cases i <;> simp [hb]
  have h0 (c : ℂ) (u : Cn 2) : ∫ ζ, D ζ (EuclideanSpace.single 1 c) u = 0 :=
    integral_fderiv_fderiv_snd_eq_zero hχ hc z c u
  have h0' (c : ℂ) (u : Cn 2) : ∫ ζ, D ζ u (EuclideanSpace.single 1 c) = 0 := by
    simp only [hsymm _ u]
    exact h0 c u
  have hexp (ζ : ℂ) : levi χ (cnPair (z, ζ)) v = levi χ (cnPair (z, ζ)) a +
      (D ζ a b + D ζ b a + D ζ b b + D ζ (I • a) (I • b) + D ζ (I • b) (I • a)
        + D ζ (I • b) (I • b)) / 4 := by
    simp only [levi, hD]
    conv_lhs => rw [hv]
    simp only [smul_add, map_add, _root_.add_apply]
    ring
  have hA : Integrable fun ζ ↦ levi χ (cnPair (z, ζ)) a :=
    ((hint a a).add (hint (I • a) (I • a))).div_const 4
  have hR : Integrable fun ζ ↦ (D ζ a b + D ζ b a + D ζ b b + D ζ (I • a) (I • b)
      + D ζ (I • b) (I • a) + D ζ (I • b) (I • b)) / 4 :=
    (((((hint _ _).add (hint _ _)).add (hint _ _)).add (hint _ _)).add (hint _ _)
      |>.add (hint _ _)).div_const 4
  have hR0 : ∫ ζ, (D ζ a b + D ζ b a + D ζ b b + D ζ (I • a) (I • b)
      + D ζ (I • b) (I • a) + D ζ (I • b) (I • b)) / 4 = 0 := by
    rw [integral_div, integral_add, integral_add, integral_add, integral_add, integral_add]
    · rw [hIb, hb, h0', h0, h0, h0', h0, h0]
      simp
    all_goals
      repeat' apply Integrable.add
      all_goals exact hint _ _
  have hsm (ζ : ℂ) : levi χ (cnPair (z, ζ)) a =
      ‖v 0‖ ^ 2 * levi χ (cnPair (z, ζ)) (EuclideanSpace.single 0 1) := by
    rw [← levi_smul hχ.contDiffAt]
    congr 1
    ext i
    fin_cases i <;> simp [ha]
  simp only [hexp]
  rw [integral_add hA hR, hR0, add_zero]
  simp only [hsm]
  rw [integral_const_mul]

/-- The Lelong–Poincaré formula for a family of parallel lines in `ℂ²`. -/
theorem integral_log_norm_mul_levi_two {δ : ℝ} (hΓ : IsSeparated δ Γ)
    (hσ : Differentiable ℂ σ) (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ) (h1 : ∀ z ∈ Γ, deriv σ z ≠ 0)
    {χ : Cn 2 → ℝ} (hχ : IsTest univ χ) (v : Cn 2) :
    ∫ x, Real.log ‖σ (x 0)‖ * levi χ x v =
      Real.pi / 2 * ‖v 0‖ ^ 2 * ∑' γ : Γ, ∫ ζ, χ !₂[(γ : ℂ), ζ] := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hc := hχ.hasCompactSupport
  have hσ0 : ∃ x : Cn 2, σ (x 0) ≠ 0 := by
    by_contra h
    push Not at h
    have h2 (z : ℂ) : σ z = 0 := by simpa using h (!₂[z, 0])
    have h3 : deriv σ 0 = 0 := by
      rw [show σ = fun _ ↦ (0 : ℂ) from funext h2, deriv_const]
    exact h1 0 ((h0 0).1 (h2 0)) h3
  have hlog : LocallyIntegrable fun x : Cn 2 ↦ Real.log ‖σ (x 0)‖ :=
    locallyIntegrable_log_norm (differentiable_coord hσ) hσ0
  have hint (u : Cn 2) : Integrable fun x ↦ Real.log ‖σ (x 0)‖ * levi χ x u := by
    refine hlog.integrable_smul_right_of_hasCompactSupport (continuous_levi hχ2 u) ?_
    refine HasCompactSupport.intro hc.isCompact fun x hx ↦ ?_
    have h2 := notMem_tsupport_iff_eventuallyEq.1 hx
    rw [levi, h2.fderiv.fderiv_eq]
    simp [Pi.zero_def]
  have hfub (u : Cn 2) : ∫ x, Real.log ‖σ (x 0)‖ * levi χ x u =
      ∫ z, Real.log ‖σ z‖ * ∫ ζ, levi χ (cnPair (z, ζ)) u := by
    rw [← measurePreserving_cnPair.integral_comp measurableEmbedding_cnPair]
    have h2 := (measurePreserving_cnPair.integrable_comp_emb measurableEmbedding_cnPair).2 (hint u)
    rw [Measure.volume_eq_prod] at h2 ⊢
    refine (integral_prod _ h2).trans ?_
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    exact integral_const_mul (Real.log ‖σ z‖) fun ζ ↦ levi χ (cnPair (z, ζ)) u
  have hfub' : ∫ x, Real.log ‖σ (x 0)‖ * levi χ x (EuclideanSpace.single 0 1) =
      ∫ ζ, ∫ z, Real.log ‖σ z‖ * levi χ (cnPair (z, ζ)) (EuclideanSpace.single 0 1) := by
    rw [← measurePreserving_cnPair.integral_comp measurableEmbedding_cnPair]
    have h2 := (measurePreserving_cnPair.integrable_comp_emb measurableEmbedding_cnPair).2
      (hint (EuclideanSpace.single 0 1))
    rw [Measure.volume_eq_prod] at h2 ⊢
    exact integral_prod_symm _ h2
  have hone (ζ : ℂ) :
      ∫ z, Real.log ‖σ z‖ * levi χ (cnPair (z, ζ)) (EuclideanSpace.single 0 1) =
        Real.pi / 2 * ∑' γ : Γ, χ (cnPair (γ, ζ)) := by
    set g : ℂ → ℝ := fun z ↦ χ (cnPair (z, ζ)) with hg
    have hge : (fun w : ℂ ↦ χ (EuclideanSpace.single 1 ζ + EuclideanSpace.single 0 w)) = g := by
      ext w
      rw [hg, add_comm]
      exact congrArg χ (cnPair_eq (w, ζ)).symm
    have hgs : ContDiff ℝ (⊤ : ℕ∞) g :=
      hχ.contDiff.comp (contDiff_cnPair.comp (contDiff_prodMk_left ζ))
    have hgc : HasCompactSupport g := hge ▸ hasCompactSupport_comp_single hc _ 0
    have hlev (z : ℂ) : levi χ (cnPair (z, ζ)) (EuclideanSpace.single 0 1) =
        Laplacian.laplacian g z / 4 := by
      have h2 := laplacian_comp_single hχ2 (EuclideanSpace.single 1 ζ) 0 z
      rw [hge, add_comm, ← cnPair_eq (z, ζ)] at h2
      linarith
    simp only [hlev, ← mul_div_assoc]
    rw [integral_div, integral_log_norm_mul_laplacian_eq hΓ hσ h0 h1 hgs hgc]
    ring
  set s : Finset ℂ := (hΓ.finite_inter (hc.isCompact.image
    (by fun_prop : Continuous fun x : Cn 2 ↦ x 0))).toFinset with hs
  have hsupp (γ : ℂ) (hγ : γ ∈ Γ) (hγs : γ ∉ s) (ζ : ℂ) : χ (cnPair (γ, ζ)) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h ↦ hγs ?_
    rw [hs, Set.Finite.mem_toFinset]
    exact ⟨hγ, _, h, by simp [cnPair]⟩
  have htsum (f : ℂ → ℝ) (hf : ∀ γ ∈ Γ, γ ∉ s → f γ = 0) : ∑' γ : Γ, f γ = ∑ a ∈ s, f a := by
    rw [tsum_subtype Γ f, tsum_eq_sum (s := s)]
    · refine Finset.sum_congr rfl fun a ha ↦ indicator_of_mem ?_ f
      rw [hs, Set.Finite.mem_toFinset] at ha
      exact ha.1
    · exact fun a ha ↦ indicator_apply_eq_zero.2 fun haΓ ↦ hf a haΓ ha
  have hgi (a : ℂ) : Integrable fun ζ ↦ χ (cnPair (a, ζ)) := by
    refine (hχ2.continuous.comp (contDiff_cnPair.continuous.comp
      (Continuous.prodMk_right a))).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro ((hasCompactSupport_comp_cnPair hc).isCompact.image
      continuous_snd) fun ζ hζ ↦ ?_
    by_contra h
    exact hζ ⟨(a, ζ), subset_tsupport _ h, rfl⟩
  have hkey : ∫ x, Real.log ‖σ (x 0)‖ * levi χ x v =
      ‖v 0‖ ^ 2 * ∫ x, Real.log ‖σ (x 0)‖ * levi χ x (EuclideanSpace.single 0 1) := by
    rw [hfub, hfub, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [integral_levi_cnPair hχ2 hc v z]
    ring
  rw [hkey, hfub']
  simp only [hone]
  rw [integral_const_mul, htsum (fun γ ↦ ∫ ζ, χ (!₂[γ, ζ]))]
  · have h2 (ζ : ℂ) : ∑' γ : Γ, χ (cnPair (γ, ζ)) = ∑ a ∈ s, χ (cnPair (a, ζ)) :=
      htsum (fun γ ↦ χ (cnPair (γ, ζ))) fun γ hγ hγs ↦ hsupp γ hγ hγs ζ
    simp only [h2]
    rw [integral_finsetSum _ fun a _ ↦ hgi a]
    simp only [cnPair]
    ring
  · intro γ hγ hγs
    exact integral_eq_zero_of_ae (ae_of_all _ fun ζ ↦ hsupp γ hγ hγs ζ)

/-- For `n = 1` the area is the counting measure. -/
theorem lintegral_area_one (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ) (hΓ : Γ.Countable) (h : Cn 1 → ℝ≥0∞) :
    ∫⁻ x, h x ∂area (fun x : Cn 1 ↦ σ (x 0)) = ∑' γ : Γ, h !₂[(γ : ℂ)] := by
  set e : ℂ → Cn 1 := fun z ↦ !₂[z] with hee
  have hinj : Function.Injective e := fun a b h ↦ by
    simpa [hee] using congrArg (fun x : Cn 1 ↦ x 0) h
  have hW : zeroSet (fun x : Cn 1 ↦ σ (x 0)) = e '' Γ := by
    ext x
    constructor
    · intro hx
      refine ⟨x 0, (h0 _).1 hx, ?_⟩
      ext i
      rw [Subsingleton.elim i 0]
      simp [hee]
    · rintro ⟨γ, hγ, rfl⟩
      simpa [zeroSet, hee] using (h0 γ).2 hγ
  rw [area, hW, show (2 * (1 : ℕ) - 2 : ℝ) = 0 by norm_num,
    lintegral_countable _ (hΓ.image e), ← (Equiv.Set.image e Γ hinj).tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  rw [Measure.hausdorffMeasure_zero_singleton, mul_one]
  rfl

/-- For `n = 2` the area is, up to a universal factor, the sum of the areas of the lines. -/
theorem exists_lintegral_area_two :
    ∃ a : ℝ≥0, 0 < a ∧ ∀ (σ : ℂ → ℂ) (Γ : Set ℂ), (∀ z, σ z = 0 ↔ z ∈ Γ) → Γ.Countable →
      ∀ h : Cn 2 → ℝ≥0∞, Measurable h →
        ∫⁻ x, h x ∂area (fun x : Cn 2 ↦ σ (x 0)) = a * ∑' γ : Γ, ∫⁻ ζ, h !₂[(γ : ℂ), ζ] := by
  have hfin : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have : Measure.IsAddHaarMeasure (μH[(2 : ℝ)] : Measure ℂ) := by
    have h : Measure.IsAddHaarMeasure (μH[(Module.finrank ℝ ℂ : ℝ)] : Measure ℂ) := inferInstance
    rwa [hfin] at h
  set a : ℝ≥0 := Measure.addHaarScalarFactor (μH[(2 : ℝ)] : Measure ℂ) volume
  have haμ : (μH[(2 : ℝ)] : Measure ℂ) = a • volume :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have ha0 : 0 < a := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨a, ha0, fun σ Γ h0 hΓ h hh ↦ ?_⟩
  set f : ℂ → ℂ → Cn 2 := fun γ ζ ↦ !₂[γ, ζ] with hf
  have hiso (γ : ℂ) : Isometry (f γ) := Isometry.of_dist_eq fun ζ ξ ↦ by
    simp [hf, EuclideanSpace.dist_eq, Real.sqrt_sq dist_nonneg]
  have hW : zeroSet (fun x : Cn 2 ↦ σ (x 0)) = ⋃ γ ∈ Γ, range (f γ) := by
    ext x
    simp only [mem_iUnion, mem_range, exists_prop]
    constructor
    · intro hx
      refine ⟨x 0, (h0 _).1 hx, x 1, ?_⟩
      ext i
      fin_cases i <;> simp [hf]
    · rintro ⟨γ, hγ, ζ, rfl⟩
      simpa [zeroSet, hf] using (h0 γ).2 hγ
  have hm (γ : ℂ) : MeasurableSet (range (f γ)) :=
    (hiso γ).isClosedEmbedding.isClosed_range.measurableSet
  have hd : Γ.PairwiseDisjoint fun γ ↦ range (f γ) := by
    intro γ _ γ' _ hne
    refine disjoint_left.2 ?_
    rintro x ⟨ζ, rfl⟩ ⟨ξ, hξ⟩
    have := congrArg (fun x : Cn 2 ↦ x 0) hξ
    exact hne (by simpa [hf] using this.symm)
  rw [area, hW, show (2 * (2 : ℕ) - 2 : ℝ) = 2 by norm_num,
    lintegral_biUnion hΓ (fun γ _ ↦ hm γ) hd, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun γ ↦ ?_
  rw [← (hiso γ).map_hausdorffMeasure (Or.inl two_pos.le),
    lintegral_map hh (hiso γ).continuous.measurable, haμ, lintegral_smul_measure]
  rfl

/-- A `C²` weight on `ℂ²` restricts to a weight on each line `{γ} × ℂ`. -/
theorem IsWeight.restrict_line {m M : ℝ} {φ : Cn 2 → ℝ} (hφ : IsWeight m M φ)
    (hφ2 : ContDiff ℝ 2 φ) (γ : ℂ) : IsWeight m M (fun x : Cn 1 ↦ φ !₂[γ, x 0]) := by
  have hlevi := ((isWeight_iff_of_contDiff hφ2).1 hφ).2
  set L : Cn 1 →L[ℂ] Cn 2 := (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).smulRight
    (EuclideanSpace.single 1 1) with hL
  have hg (x : Cn 1) : (!₂[γ, x 0] : Cn 2) = EuclideanSpace.single 0 γ + L x := by
    ext i
    fin_cases i <;> simp [hL]
  have han (x : Cn 1) : AnalyticAt ℂ (fun y : Cn 1 ↦ EuclideanSpace.single 0 γ + L y) x :=
    analyticAt_const.add (L.analyticAt x)
  simp only [hg]
  have hsm : ContDiff ℝ 2 fun y : Cn 1 ↦ φ (EuclideanSpace.single 0 γ + L y) :=
    hφ2.comp (contDiff_const.add (L.restrictScalars ℝ).contDiff)
  refine (isWeight_iff_of_contDiff hsm).2 ⟨hφ.pos, fun x v ↦ ?_⟩
  rw [levi_comp_analyticAt hφ2.contDiffAt (han x), fderiv_const_add, L.fderiv]
  have hn : ‖L v‖ = ‖v‖ := by
    rw [hL]
    simp [norm_smul, EuclideanSpace.norm_eq]
  rw [← hn]
  exact hlevi _ _

end FH
