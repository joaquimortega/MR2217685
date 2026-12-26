/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.FlatMass
public import FockHypersurfaces.Area
public import FockHypersurfaces.Gauge
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Uniform flatness without normal vectors, and its limits

Translates and multiplications by `e^{-H}` of uniformly flat hypersurfaces, a formulation of
condition (F) that passes to limits, and a lower bound of `dT` on `W`; see
`blueprint/M21_Omitted.md`, part A.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate InnerProductSpace

public section

namespace FH

variable {n : ℕ} {ε : ℝ} {T : Cn n → ℂ}

/-- The translate of a defining function is a defining function. -/
theorem IsDefining.comp_add (hT : IsDefining T) (a : Cn n) : IsDefining fun z ↦ T (z + a) where
  differentiable := hT.differentiable.comp (differentiable_id.add_const a)
  fderiv_ne_zero z hz := by
    rw [fderiv_comp_add_right]
    exact hT.fderiv_ne_zero _ hz

/-- The translate of a uniformly flat hypersurface is uniformly flat. -/
theorem IsUniformlyFlat.comp_add (h : IsUniformlyFlat ε T) (a : Cn n) :
    IsUniformlyFlat ε fun z ↦ T (z + a) where
  pos := h.pos
  injective w₁ hw₁ w₂ hw₂ ν₁ hν₁ ν₂ hν₂ h₁ h₂ heq := by
    rw [fderiv_comp_add_right] at hν₁ hν₂
    have := h.injective (w₁ + a) hw₁ (w₂ + a) hw₂ ν₁ hν₁ ν₂ hν₂ h₁ h₂
      (by rw [add_right_comm, heq, add_right_comm])
    exact add_right_cancel this

private lemma fderiv_mul_exp (hT : Differentiable ℂ T) {H : Cn n → ℂ} (hH : Differentiable ℂ H)
    {w : Cn n} (hw : T w = 0) :
    fderiv ℂ (fun z ↦ T z * cexp (-H z)) w = cexp (-H w) • fderiv ℂ T w := by
  have hE : DifferentiableAt ℂ (fun z ↦ cexp (-H z)) w := (hH w).neg.cexp
  ext v
  simp [fderiv_fun_mul (hT w) hE, hw]

/-- Multiplication by `e^{-H}` does not change the zero set. -/
theorem zeroSet_mul_exp (T H : Cn n → ℂ) : zeroSet (fun z ↦ T z * cexp (-H z)) = zeroSet T := by
  ext z
  simp [zeroSet, Complex.exp_ne_zero]

/-- `T e^{-H}` is a defining function of the same hypersurface. -/
theorem IsDefining.mul_exp (hT : IsDefining T) {H : Cn n → ℂ} (hH : Differentiable ℂ H) :
    IsDefining fun z ↦ T z * cexp (-H z) where
  differentiable := hT.differentiable.mul hH.neg.cexp
  fderiv_ne_zero z hz := by
    have hz' : T z = 0 := by simpa [Complex.exp_ne_zero] using hz
    rw [fderiv_mul_exp hT.differentiable hH hz']
    exact smul_ne_zero (Complex.exp_ne_zero _) (hT.fderiv_ne_zero z hz')

/-- Uniform flatness does not depend on the factor `e^{-H}`. -/
theorem IsUniformlyFlat.mul_exp (h : IsUniformlyFlat ε T) (hT : Differentiable ℂ T)
    {H : Cn n → ℂ} (hH : Differentiable ℂ H) :
    IsUniformlyFlat ε fun z ↦ T z * cexp (-H z) where
  pos := h.pos
  injective w₁ hw₁ w₂ hw₂ ν₁ hν₁ ν₂ hν₂ h₁ h₂ heq := by
    rw [zeroSet_mul_exp] at hw₁ hw₂
    have hker (w : Cn n) (hw : T w = 0) :
        (fderiv ℂ (fun z ↦ T z * cexp (-H z)) w).toLinearMap.ker
          = (fderiv ℂ T w).toLinearMap.ker := by
      rw [fderiv_mul_exp hT hH hw]
      ext x
      simp [Complex.exp_ne_zero]
    rw [hker w₁ hw₁] at hν₁
    rw [hker w₂ hw₂] at hν₂
    exact h.injective w₁ hw₁ w₂ hw₂ ν₁ hν₁ ν₂ hν₂ h₁ h₂ heq

/-! ### Normal vectors -/

private lemma exists_gradient (L : Cn n →L[ℂ] ℂ) :
    ∃ g : Cn n, (∀ x, L x = ⟪g, x⟫_ℂ) ∧ ‖g‖ = ‖L‖ ∧ g ∈ L.toLinearMap.kerᗮ ∧
      ∀ ν ∈ L.toLinearMap.kerᗮ, ∃ c : ℂ, ν = c • g := by
  set g := (InnerProductSpace.toDual ℂ (Cn n)).symm L with hg
  have hL (x : Cn n) : L x = ⟪g, x⟫_ℂ := (InnerProductSpace.toDual_symm_apply).symm
  have hker : L.toLinearMap.ker = (ℂ ∙ g)ᗮ := by
    ext x
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [hL]
  have hperp : L.toLinearMap.kerᗮ = ℂ ∙ g := by
    rw [hker, Submodule.orthogonal_orthogonal]
  refine ⟨g, hL, by rw [hg, LinearIsometryEquiv.norm_map], ?_, fun ν hν ↦ ?_⟩
  · rw [hperp]; exact Submodule.mem_span_singleton_self g
  · rw [hperp, Submodule.mem_span_singleton] at hν
    obtain ⟨c, hc⟩ := hν
    exact ⟨c, hc.symm⟩

private lemma norm_fderiv_sub_le_of_lt (hT : IsDefining T) (hW : IsUniformlyFlat ε T)
    {w₁ w₂ : Cn n} (hw₁ : w₁ ∈ zeroSet T) (hw₂ : w₂ ∈ zeroSet T) (hne : w₂ ≠ w₁) {s : ℝ}
    (hs : 0 < s) (hsε : s < ε) :
    s * ‖fderiv ℂ T w₁ (w₂ - w₁)‖ ≤ ‖fderiv ℂ T w₁‖ * ‖w₂ - w₁‖ ^ 2 / 2 := by
  obtain ⟨g, hL, hgn, hg, -⟩ := exists_gradient (fderiv ℂ T w₁)
  set d := w₂ - w₁ with hd
  set l := fderiv ℂ T w₁ d with hl
  rcases eq_or_ne l 0 with h0 | h0
  · rw [h0, norm_zero, mul_zero]; positivity
  have hg0 : g ≠ 0 := fun h ↦ h0 (by rw [hl, hL, h, inner_zero_left])
  have hgpos : 0 < ‖g‖ := norm_pos_iff.2 hg0
  have : 0 < ‖l‖ := norm_pos_iff.2 h0
  set c : ℂ := (s / (‖g‖ * ‖l‖) : ℝ) * l with hc
  set ν := c • g with hν
  have hνn : ‖ν‖ = s := by
    rw [hν, norm_smul, hc, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hinner : (⟪ν, d⟫_ℂ).re = s * ‖l‖ / ‖g‖ := by
    have : ⟪ν, d⟫_ℂ = (s / (‖g‖ * ‖l‖) : ℝ) * (conj l * l) := by
      rw [hν, inner_smul_left, ← hL, ← hl, hc, map_mul, conj_ofReal, mul_assoc]
    rw [this, conj_mul', ← ofReal_pow, ← ofReal_mul, ofReal_re]
    field_simp
  have hlt := norm_lt_dist_of_normal hT hW hw₁ (Submodule.smul_mem _ c hg)
    (by rw [← hν, hνn]; exact hsε) hw₂ hne
  rw [← hν, hνn, dist_eq_norm] at hlt
  have hrw : w₁ + ν - w₂ = ν - d := by rw [hd]; abel
  rw [hrw] at hlt
  have hsq : s ^ 2 < ‖ν - d‖ ^ 2 := pow_lt_pow_left₀ hlt hs.le two_ne_zero
  rw [@norm_sub_sq ℂ, hνn, RCLike.re_to_complex, hinner] at hsq
  have h2 : s * ‖l‖ / ‖g‖ ≤ ‖d‖ ^ 2 / 2 := by linarith
  rw [div_le_iff₀ hgpos] at h2
  rw [← hgn]
  linarith

/-- Condition (F) implies `|dT(w₁)(w₂ - w₁)| ≤ |dT(w₁)| |w₂ - w₁|² / (2ε)` on `W`. -/
theorem IsUniformlyFlat.norm_fderiv_sub_le (hW : IsUniformlyFlat ε T) (hT : IsDefining T)
    {w₁ w₂ : Cn n} (hw₁ : w₁ ∈ zeroSet T) (hw₂ : w₂ ∈ zeroSet T) :
    ‖fderiv ℂ T w₁ (w₂ - w₁)‖ ≤ ‖fderiv ℂ T w₁‖ * ‖w₂ - w₁‖ ^ 2 / (2 * ε) := by
  have hε := hW.pos
  rcases eq_or_ne w₂ w₁ with rfl | hne
  · simp
  have h : Tendsto (fun s : ℝ ↦ s * ‖fderiv ℂ T w₁ (w₂ - w₁)‖) (𝓝[<] ε)
      (𝓝 (ε * ‖fderiv ℂ T w₁ (w₂ - w₁)‖)) :=
    (tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds
  have hle : ε * ‖fderiv ℂ T w₁ (w₂ - w₁)‖ ≤ ‖fderiv ℂ T w₁‖ * ‖w₂ - w₁‖ ^ 2 / 2 := by
    refine le_of_tendsto h ?_
    filter_upwards [Ioo_mem_nhdsLT hε] with s hs
    exact norm_fderiv_sub_le_of_lt hT hW hw₁ hw₂ hne hs.1 hs.2
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The converse of `IsUniformlyFlat.norm_fderiv_sub_le`. -/
theorem isUniformlyFlat_of_norm_fderiv_sub_le (hε : 0 < ε)
    (h : ∀ w₁ ∈ zeroSet T, ∀ w₂ ∈ zeroSet T,
      ‖fderiv ℂ T w₁ (w₂ - w₁)‖ ≤ ‖fderiv ℂ T w₁‖ * ‖w₂ - w₁‖ ^ 2 / (2 * ε)) :
    IsUniformlyFlat ε T where
  pos := hε
  injective w₁ hw₁ w₂ hw₂ ν₁ hν₁ ν₂ hν₂ h₁ h₂ heq := by
    by_contra hne
    set d := w₂ - w₁ with hd
    have hd0 : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    have key (w d : Cn n) (ν : Cn n) (hν : ν ∈ (fderiv ℂ T w).toLinearMap.kerᗮ) (hνε : ‖ν‖ < ε)
        (hd0 : 0 < ‖d‖)
        (hb : ‖fderiv ℂ T w d‖ ≤ ‖fderiv ℂ T w‖ * ‖d‖ ^ 2 / (2 * ε)) :
        ‖⟪ν, d⟫_ℂ‖ < ‖d‖ ^ 2 / 2 := by
      obtain ⟨g, hL, hgn, -, hspan⟩ := exists_gradient (fderiv ℂ T w)
      obtain ⟨c, hc⟩ := hspan ν hν
      have h1 : ‖⟪ν, d⟫_ℂ‖ = ‖c‖ * ‖fderiv ℂ T w d‖ := by
        rw [hc, inner_smul_left, ← hL, norm_mul, RCLike.norm_conj]
      have h2 : ‖⟪ν, d⟫_ℂ‖ ≤ ‖ν‖ * ‖d‖ ^ 2 / (2 * ε) := by
        rw [h1, hc, norm_smul, hgn]
        refine (mul_le_mul_of_nonneg_left hb (norm_nonneg c)).trans_eq ?_
        ring
      refine h2.trans_lt ?_
      rw [div_lt_iff₀ (by positivity)]
      have h3 := mul_lt_mul_of_pos_right hνε (pow_pos hd0 2)
      linarith
    have hν : d = ν₁ - ν₂ := by
      rw [hd, sub_eq_sub_iff_add_eq_add, ← heq, add_comm]
    have e₁ := key w₁ d ν₁ hν₁ h₁ hd0 (h w₁ hw₁ w₂ hw₂)
    have e₂ := key w₂ (-d) ν₂ hν₂ h₂ (by rwa [norm_neg])
      (by rw [hd, neg_sub]; exact h w₂ hw₂ w₁ hw₁)
    rw [inner_neg_right, norm_neg, norm_neg] at e₂
    have h3 : ‖d‖ ^ 2 ≤ ‖⟪ν₁, d⟫_ℂ‖ + ‖⟪ν₂, d⟫_ℂ‖ := by
      have h4 : ⟪d, d⟫_ℂ = ⟪ν₁, d⟫_ℂ - ⟪ν₂, d⟫_ℂ := by
        rw [← inner_sub_left, ← hν]
      have h5 : ‖⟪d, d⟫_ℂ‖ = ‖d‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
      rw [← h5, h4]
      exact norm_sub_le _ _
    linarith

/-! ### Limits -/

/-- Holomorphic functions that converge locally uniformly have derivatives that converge, also
along convergent points. -/
theorem tendsto_fderiv_of_tendstoLocallyUniformly {f : ℕ → Cn n → ℂ} {F : Cn n → ℂ}
    (hf : ∀ k, Differentiable ℂ (f k)) (hF : Differentiable ℂ F)
    (h : TendstoLocallyUniformly f F atTop) {b : ℕ → Cn n} {w : Cn n}
    (hb : Tendsto b atTop (𝓝 w)) :
    Tendsto (fun k ↦ fderiv ℂ (f k) (b k)) atTop (𝓝 (fderiv ℂ F w)) := by
  have hcont : Continuous (fderiv ℂ F) := hF.fderiv_of_finiteDimensional.continuous
  have hu := (tendstoLocallyUniformly_iff_forall_isCompact.1 h) _ (isCompact_closedBall w 2)
  have h1 : Tendsto (fun k ↦ fderiv ℂ (f k) (b k) - fderiv ℂ F (b k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hu) (η / 4) (by positivity),
      hb.eventually (ball_mem_nhds w one_pos)] with k hk hbk
    have hsub : ball (b k) 1 ⊆ closedBall w 2 := fun x hx ↦ by
      rw [mem_ball] at hx
      have hbk' : dist (b k) w < 1 := hbk
      rw [mem_closedBall]
      linarith [dist_triangle x (b k) w, hbk']
    have hcauchy := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le (f := f k - F) (c := b k)
      (M := η / 4) ((hf k).sub hF).differentiableOn one_pos fun x hx ↦ by
        have := hk x (hsub hx)
        rw [dist_comm, dist_eq_norm] at this
        exact this.le
    rw [fderiv_sub (hf k _) (hF _)] at hcauchy
    rw [dist_zero_right]
    exact hcauchy.trans_lt (by linarith)
  simpa using h1.add ((hcont.tendsto w).comp hb)

/-- A limit of uniformly flat hypersurfaces is uniformly flat, if each of its points is a limit of
points at which the derivatives converge. -/
theorem isUniformlyFlat_of_tendsto (hε : 0 < ε) {f : ℕ → Cn n → ℂ} {F : Cn n → ℂ}
    (hf : ∀ k, IsDefining (f k)) (hflat : ∀ k, IsUniformlyFlat ε (f k))
    (h : ∀ w ∈ zeroSet F, ∃ b : ℕ → Cn n, (∀ᶠ k in atTop, b k ∈ zeroSet (f k)) ∧
      Tendsto b atTop (𝓝 w) ∧
      Tendsto (fun k ↦ fderiv ℂ (f k) (b k)) atTop (𝓝 (fderiv ℂ F w))) :
    IsUniformlyFlat ε F := by
  refine isUniformlyFlat_of_norm_fderiv_sub_le hε fun w₁ hw₁ w₂ hw₂ ↦ ?_
  obtain ⟨b, hbm, hb, hd⟩ := h w₁ hw₁
  obtain ⟨c, hcm, hc, -⟩ := h w₂ hw₂
  have hsub := hc.sub hb
  have happ : Tendsto (fun k ↦ fderiv ℂ (f k) (b k) (c k - b k)) atTop
      (𝓝 (fderiv ℂ F w₁ (w₂ - w₁))) :=
    (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hd.prodMk_nhds hsub)
  refine le_of_tendsto_of_tendsto happ.norm ((hd.norm.mul (hsub.norm.pow 2)).div_const _) ?_
  filter_upwards [hbm, hcm] with k h₁ h₂
  exact (hflat k).norm_fderiv_sub_le (hf k) h₁ h₂

/-! ### A lower bound for the derivative -/

private lemma minimum_dslope {g : ℂ → ℂ} (hg : Differentiable ℂ g) {r c : ℝ} (hr : 0 < r)
    (hc : 0 < c) (hne : ∀ t ∈ closedBall (0 : ℂ) r, dslope g 0 t ≠ 0)
    (hb : ∀ t ∈ sphere (0 : ℂ) r, c ≤ ‖g t‖) (h0 : g 0 = 0) :
    c / r ≤ ‖deriv g 0‖ := by
  have hd : Differentiable ℂ (dslope g 0) := by
    rw [← differentiableOn_univ, differentiableOn_dslope univ_mem, differentiableOn_univ]
    exact hg
  have hinv : DiffContOnCl ℂ (fun t ↦ (dslope g 0 t)⁻¹) (ball 0 r) := by
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · exact ((hd t).inv (hne t (ball_subset_closedBall ht))).differentiableWithinAt
    · rw [closure_ball _ hr.ne']
      exact hd.continuous.continuousOn.inv₀ hne
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le (C := r / c) isBounded_ball hinv
    (fun t ht ↦ ?_) (subset_closure (mem_ball_self hr))
  · rw [dslope_same, norm_inv] at h
    have hpos : 0 < ‖deriv g 0‖ := by
      have := norm_pos_iff.2 (hne 0 (mem_closedBall_self hr.le))
      rwa [dslope_same] at this
    rw [inv_le_comm₀ hpos (by positivity), inv_div] at h
    exact h
  · rw [frontier_ball _ hr.ne'] at ht
    have htn : ‖t‖ = r := by simpa using ht
    have ht0 : t ≠ 0 := norm_pos_iff.1 (htn ▸ hr)
    rw [norm_inv, dslope_of_ne _ ht0, slope_def_field, h0, sub_zero, sub_zero, norm_div, htn,
      inv_div]
    exact div_le_div_of_nonneg_left hr.le hc (hb t ht)

/-- If `|T| ≥ c` at the points at distance `ε/2` from `W` on the normal line at `w`, then
`|dT(w)| ≥ 2c/ε`. -/
theorem le_norm_fderiv_of_normal (hT : IsDefining T) (hW : IsUniformlyFlat ε T) {w : Cn n}
    (hw : w ∈ zeroSet T) {c : ℝ} (hc : 0 < c)
    (h : ∀ z, dist z w = ε / 2 → (∀ w' ∈ zeroSet T, ε / 2 ≤ dist z w') → c ≤ ‖T z‖) :
    c / (ε / 2) ≤ ‖fderiv ℂ T w‖ := by
  have hε := hW.pos
  obtain ⟨g, hL, -, hg, -⟩ := exists_gradient (fderiv ℂ T w)
  have hg0 : g ≠ 0 := fun h0 ↦ hT.fderiv_ne_zero w hw
    (ContinuousLinearMap.ext fun x ↦ by rw [hL, h0, inner_zero_left]; rfl)
  set ν : Cn n := ((‖g‖⁻¹ : ℝ) : ℂ) • g with hν
  have hνn : ‖ν‖ = 1 := by
    rw [hν, norm_smul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hg0)]
  have hνk : ν ∈ (fderiv ℂ T w).toLinearMap.kerᗮ := Submodule.smul_mem _ _ hg
  have hnorm (t : ℂ) : ‖t • ν‖ = ‖t‖ := by rw [norm_smul, hνn, mul_one]
  have hoff (t : ℂ) (ht : ‖t‖ < ε) (w' : Cn n) (hw' : w' ∈ zeroSet T) (hne : w' ≠ w) :
      ‖t‖ < dist (w + t • ν) w' := by
    have := norm_lt_dist_of_normal hT hW hw (Submodule.smul_mem _ t hνk)
      (by rwa [hnorm]) hw' hne
    rwa [hnorm] at this
  set q : ℂ → ℂ := fun t ↦ T (w + t • ν) with hq
  have hqd : Differentiable ℂ q :=
    hT.differentiable.comp ((differentiable_id.smul_const ν).const_add w)
  have hq0 : q 0 = 0 := by simpa [hq, zeroSet] using hw
  have hderiv : deriv q 0 = fderiv ℂ T w ν := by
    have h1 : HasDerivAt (fun t : ℂ ↦ w + t • ν) ν 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const ν).const_add w
    have h2 : HasFDerivAt T (fderiv ℂ T w) (w + (0 : ℂ) • ν) := by
      simpa using (hT.differentiable w).hasFDerivAt
    exact (h2.comp_hasDerivAt 0 h1).deriv
  have hne : ∀ t ∈ closedBall (0 : ℂ) (ε / 2), dslope q 0 t ≠ 0 := by
    intro t ht
    rw [mem_closedBall_zero_iff] at ht
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [dslope_same, hderiv]
      intro h0
      have : ν ∈ (fderiv ℂ T w).toLinearMap.ker := h0
      have h1 := Submodule.inner_right_of_mem_orthogonal this hνk
      rw [inner_self_eq_zero] at h1
      rw [h1, norm_zero] at hνn
      exact zero_ne_one hνn
    · rw [dslope_of_ne _ ht0, slope_def_field, hq0, sub_zero, sub_zero]
      refine div_ne_zero (fun h0 ↦ ?_) ht0
      have hmem : w + t • ν ∈ zeroSet T := h0
      have hne : w + t • ν ≠ w := by
        rw [Ne, add_eq_left, ← norm_eq_zero, hnorm, norm_eq_zero]
        exact ht0
      have := hoff t (by linarith) _ hmem hne
      rw [dist_self] at this
      exact absurd this (not_lt.2 (norm_nonneg t))
  have hbd : ∀ t ∈ sphere (0 : ℂ) (ε / 2), c ≤ ‖q t‖ := by
    intro t ht
    rw [mem_sphere_zero_iff_norm] at ht
    have hd : dist (w + t • ν) w = ε / 2 := by rw [dist_eq_norm, add_sub_cancel_left, hnorm, ht]
    refine h _ hd fun w' hw' ↦ ?_
    rcases eq_or_ne w' w with rfl | hne
    · exact hd.ge
    · exact ht ▸ (hoff t (by linarith) w' hw' hne).le
  have := minimum_dslope hqd (by positivity) hc hne hbd hq0
  rw [hderiv] at this
  refine this.trans (((fderiv ℂ T w).le_opNorm ν).trans_eq ?_)
  rw [hνn, mul_one]

end FH
