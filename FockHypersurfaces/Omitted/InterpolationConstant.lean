/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Omitted.Discretize
public import FockHypersurfaces.Sequences.Slices
public import TauCeti.Analysis.Complex.UniformLimit

/-!
# The constant of interpolation

The spaces `BF^p_φ`, `1 ≤ p ≤ ∞`, are complete, and interpolation can be done with control of the
norm; see `blueprint/M21_Omitted.md`, D3, step 1.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

public section

namespace FH

variable {n : ℕ} {m M : ℝ} {φ : Cn n → ℝ} {p : ℝ≥0∞}

/-- A series of entire functions whose norms are summable converges locally uniformly, if point
evaluations are bounded. -/
private lemma tendstoLocallyUniformly_of_tsum_fockNorm (hφ : Continuous φ) {C : ℝ≥0}
    (hC : ∀ f : Cn n → ℂ, Differentiable ℂ f → ∀ z,
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ C * fockNorm φ p f)
    {F : ℕ → Cn n → ℂ} (hF : ∀ k, MemFock φ p (F k)) (hs : ∑' k, fockNorm φ p (F k) < ⊤) :
    TendstoLocallyUniformly (fun N z ↦ ∑ k ∈ Finset.range N, F k z) (fun z ↦ ∑' k, F k z)
        atTop ∧ ∀ z, Summable fun k ↦ F k z := by
  set b : ℕ → ℝ := fun k ↦ (fockNorm φ p (F k)).toReal
  have hb : Summable b := ENNReal.summable_toReal hs.ne
  have hpt (k : ℕ) (z : Cn n) : ‖F k z‖ ≤ C * b k * Real.exp (φ z) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (hF k).2.ne)
      (hC (F k) (hF k).1 z)
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.coe_toReal,
      Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
    exact h
  have hK (K : Set (Cn n)) (hK : IsCompact K) : ∃ B : ℝ, ∀ k, ∀ z ∈ K, ‖F k z‖ ≤ C * b k * B := by
    obtain ⟨B, hB⟩ := hK.bddAbove_image (Real.continuous_exp.comp hφ).continuousOn
    exact ⟨B, fun k z hz ↦ (hpt k z).trans (mul_le_mul_of_nonneg_left
      (hB (mem_image_of_mem _ hz)) (mul_nonneg C.coe_nonneg ENNReal.toReal_nonneg))⟩
  refine ⟨tendstoLocallyUniformly_iff_forall_isCompact.2 fun K hKc ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨B, hB⟩ := hK K hKc
    exact tendstoUniformlyOn_tsum_nat ((hb.mul_left _).mul_right B) hB
  · exact .of_norm_bounded ((hb.mul_left _).mul_right _) fun k ↦ hpt k z

/-- The norm of the sum of a series is at most the sum of the norms. -/
private lemma fockNorm_tsum_le (hφ : Continuous φ) (hp : 1 ≤ p) {F : ℕ → Cn n → ℂ}
    (hF : ∀ k, Continuous (F k)) (hs : ∀ z, Summable fun k ↦ F k z) :
    fockNorm φ p (fun z ↦ ∑' k, F k z) ≤ ∑' k, fockNorm φ p (F k) := by
  have hlim (z : Cn n) : Tendsto
      (fun N ↦ ‖∑ k ∈ Finset.range N, F k z‖ * Real.exp (-φ z)) atTop
      (𝓝 (‖∑' k, F k z‖ * Real.exp (-φ z))) :=
    ((hs z).hasSum.tendsto_sum_nat.norm).mul_const _
  rcases eq_or_ne p ⊤ with rfl | hp'
  · rw [fockNorm_top]
    refine iSup_le fun z ↦ le_of_tendsto' (ENNReal.tendsto_ofReal (hlim z)) fun N ↦ ?_
    refine le_trans ?_ (sum_le_tsum (Finset.range N))
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (norm_sum_le _ _)
      (Real.exp_pos _).le)).trans ?_
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
    exact Finset.sum_le_sum fun k _ ↦ ofReal_le_fockNorm_top φ (F k) z
  simp only [fockNorm, ite_eq_right hp']
  set g : ℕ → Cn n → ℝ := fun k z ↦ ‖F k z‖ * Real.exp (-φ z) with hg
  set S : ℕ → Cn n → ℝ := fun N z ↦ ‖∑ k ∈ Finset.range N, F k z‖ * Real.exp (-φ z)
  have hSc (N : ℕ) : Continuous (S N) :=
    (continuous_finsetSum _ fun k _ ↦ hF k).norm.mul (Real.continuous_exp.comp hφ.neg)
  have hlimc : AEStronglyMeasurable (fun z ↦ ‖∑' k, F k z‖ * Real.exp (-φ z)) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ (hSc N).aestronglyMeasurable)
      (ae_of_all _ hlim)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun N ↦ (hSc N).aestronglyMeasurable) _ hlimc
    (ae_of_all _ hlim)).trans (liminf_le_of_frequently_le' (Frequently.of_forall fun N ↦ ?_))
  refine le_trans ?_ (sum_le_tsum (Finset.range N))
  refine le_trans (eLpNorm_mono_real (g := ∑ k ∈ Finset.range N, g k)
    (hSc N).aestronglyMeasurable fun z ↦ ?_) (eLpNorm_sum_le hp)
  rw [Real.norm_of_nonneg (by positivity), Finset.sum_apply]
  simp only [S, hg, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le

/-- Completeness of `BF^p_φ`, `1 ≤ p ≤ ∞`, for a continuous weight with bounded point
evaluations. -/
theorem exists_memFock_tsum_of_le (hφ : Continuous φ) (hp : 1 ≤ p) {C : ℝ≥0}
    (hC : ∀ f : Cn n → ℂ, Differentiable ℂ f → ∀ z,
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ C * fockNorm φ p f)
    {F : ℕ → Cn n → ℂ} (hF : ∀ k, MemFock φ p (F k)) (hs : ∑' k, fockNorm φ p (F k) < ∞) :
    ∃ G : Cn n → ℂ, MemFock φ p G ∧ fockNorm φ p G ≤ ∑' k, fockNorm φ p (F k) ∧
      ∀ z, HasSum (fun k ↦ F k z) (G z) := by
  obtain ⟨hlu, hsum⟩ := tendstoLocallyUniformly_of_tsum_fockNorm hφ hC hF hs
  have hG : Differentiable ℂ fun z ↦ ∑' k, F k z := by
    refine differentiableOn_univ.1 ((tendstoLocallyUniformlyOn_univ.2
      hlu).differentiableOn_of_locallyCompactSpace (Eventually.of_forall fun N ↦ ?_) isOpen_univ)
    exact (Differentiable.fun_sum fun k _ ↦ (hF k).1).differentiableOn
  have hle := fockNorm_tsum_le hφ hp (fun k ↦ (hF k).1.continuous) hsum
  exact ⟨_, ⟨hG, hle.trans_lt hs⟩, hle, fun z ↦ (hsum z).hasSum⟩

/-- The space `BF^p_φ`, `1 ≤ p ≤ ∞`, is complete: an absolutely convergent series converges at each
point to an element of the space. -/
theorem exists_memFock_tsum (hφ : IsWeight m M φ) (hp : 1 ≤ p) {F : ℕ → Cn n → ℂ}
    (hF : ∀ k, MemFock φ p (F k)) (hs : ∑' k, fockNorm φ p (F k) < ∞) :
    ∃ G : Cn n → ℂ, MemFock φ p G ∧ fockNorm φ p G ≤ ∑' k, fockNorm φ p (F k) ∧
      ∀ z, HasSum (fun k ↦ F k z) (G z) := by
  obtain ⟨C, hC⟩ := exists_weighted_le_fockNorm (n := n) hφ (zero_lt_one.trans_le hp).ne'
  exact exists_memFock_tsum_of_le hφ.continuous hp hC hF hs

/-- The `ℓ^p` norm of an element of `lp` as a sum or supremum in `[0, ∞]`. -/
private lemma ofReal_norm_lp {ι : Type*} [Fact (1 ≤ p)] (b : lp (fun _ : ι ↦ ℂ) p) :
    ENNReal.ofReal ‖b‖ = lpSum p (fun i ↦ ‖b i‖ₑ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  unfold lpSum
  split_ifs with hp'
  · subst hp'
    have h (i : ι) : ‖b i‖ₑ ≤ ENNReal.ofReal ‖b‖ := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm hp0 b i)
    refine le_antisymm ?_ (iSup_le h)
    have htop : ⨆ i, ‖b i‖ₑ ≠ ⊤ := ((iSup_le h).trans_lt ENNReal.ofReal_lt_top).ne
    refine ENNReal.ofReal_le_of_le_toReal (lp.norm_le_of_forall_le ENNReal.toReal_nonneg fun i ↦ ?_)
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono htop (le_iSup (fun i ↦ ‖b i‖ₑ) i)
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  rw [lp.norm_eq_tsum_rpow hq0, ← ENNReal.ofReal_rpow_of_nonneg
    (tsum_nonneg fun i ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
    ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.rpow_nonneg (norm_nonneg _) _)
      ((lp.memℓp b).summable hq0)]
  congr 1
  exact tsum_congr fun i ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ofReal_norm]

/-- A family with a finite `ℓ^p` norm belongs to `lp`. -/
private lemma memℓp_of_lpSum_lt_top {ι : Type*} (hp : p ≠ 0) {b : ι → ℂ}
    (h : lpSum p (fun i ↦ ‖b i‖ₑ) < ⊤) : Memℓp b p := by
  unfold lpSum at h
  split_ifs at h with hp'
  · subst hp'
    refine memℓp_infty ⟨(⨆ i, ‖b i‖ₑ).toReal, ?_⟩
    rintro _ ⟨i, rfl⟩
    change ‖b i‖ ≤ _
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono h.ne (le_iSup (fun i ↦ ‖b i‖ₑ) i)
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  refine memℓp_gen ?_
  have h' := (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).1 h
  refine (ENNReal.summable_toReal h'.ne).congr fun i ↦ ?_
  rw [← ENNReal.toReal_rpow, toReal_eNorm]

private lemma seqNorm_eq_lpSum (φ : Cn n → ℝ) (p : ℝ≥0∞) (A : Set (Cn n)) (a : Cn n → ℂ) :
    seqNorm φ p A a = lpSum p (fun s : A ↦ ‖a s * (Real.exp (-φ s) : ℂ)‖ₑ) := by
  have h (s : A) : ‖a s * (Real.exp (-φ s) : ℂ)‖ₑ =
      ENNReal.ofReal (‖a s‖ * Real.exp (-φ s)) := by
    rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp_rw [h]
  unfold seqNorm lpSum
  rw [iSup_subtype']

private lemma fockNorm_sub_le (hφ : Continuous φ) (hp : 1 ≤ p) {F G : Cn n → ℂ}
    (hF : Continuous F) (hG : Continuous G) :
    fockNorm φ p (fun z ↦ F z - G z) ≤ fockNorm φ p F + fockNorm φ p G := by
  have hpt (z : Cn n) : ‖F z - G z‖ * Real.exp (-φ z) ≤
      ‖F z‖ * Real.exp (-φ z) + ‖G z‖ * Real.exp (-φ z) := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_pos _).le
  rcases eq_or_ne p ⊤ with rfl | hp'
  · rw [fockNorm_top]
    refine iSup_le fun z ↦ ?_
    refine (ENNReal.ofReal_le_ofReal (hpt z)).trans (ENNReal.ofReal_add_le.trans ?_)
    exact add_le_add (ofReal_le_fockNorm_top φ F z) (ofReal_le_fockNorm_top φ G z)
  simp only [fockNorm, ite_eq_right hp']
  have hm {H : Cn n → ℂ} (hH : Continuous H) :
      AEStronglyMeasurable (fun z ↦ ‖H z‖ * Real.exp (-φ z)) volume :=
    (hH.norm.mul (Real.continuous_exp.comp hφ.neg)).aestronglyMeasurable
  refine le_trans (eLpNorm_mono_real (hm (H := fun z ↦ F z - G z) (hF.sub hG)) fun z ↦ ?_)
    (eLpNorm_add_le hp)
  rw [Real.norm_of_nonneg (by positivity)]
  exact hpt z

private lemma fockNorm_const_mul (φ : Cn n → ℝ) (p : ℝ≥0∞) (c : ℂ) (F : Cn n → ℂ) :
    fockNorm φ p (fun z ↦ c * F z) = ‖c‖ₑ * fockNorm φ p F := by
  have h (z : Cn n) : ‖c * F z‖ * Real.exp (-φ z) = ‖c‖ * (‖F z‖ * Real.exp (-φ z)) := by
    rw [norm_mul, mul_assoc]
  unfold fockNorm
  simp_rw [h]
  split_ifs
  · simp_rw [ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm, ENNReal.mul_iSup]
  · refine (eLpNorm_const_smul ‖c‖ (fun z ↦ ‖F z‖ * Real.exp (-φ z)) p volume).trans ?_
    rw [Real.eNorm_of_nonneg (norm_nonneg _), ofReal_norm]

/-- The weighted restrictions to `A` of the elements of `BF^p_φ` of norm at most `R`. -/
private def traceBall (φ : Cn n → ℝ) (p : ℝ≥0∞) (A : Set (Cn n)) (R : ℝ) :
    Set (lp (fun _ : A ↦ ℂ) p) :=
  {b | ∃ F : Cn n → ℂ, MemFock φ p F ∧ fockNorm φ p F ≤ ENNReal.ofReal R ∧
    ∀ s : A, F s * (Real.exp (-φ s) : ℂ) = b s}

private lemma sub_mem_traceBall (hφ : Continuous φ) (hp : 1 ≤ p) {A : Set (Cn n)} {R R' : ℝ}
    (hR : 0 ≤ R) (hR' : 0 ≤ R') {b b' : lp (fun _ : A ↦ ℂ) p} (h : b ∈ traceBall φ p A R)
    (h' : b' ∈ traceBall φ p A R') : b - b' ∈ traceBall φ p A (R + R') := by
  obtain ⟨F, hF, hFn, hFs⟩ := h
  obtain ⟨G, hG, hGn, hGs⟩ := h'
  have hle : fockNorm φ p (fun z ↦ F z - G z) ≤ ENNReal.ofReal (R + R') := by
    rw [ENNReal.ofReal_add hR hR']
    exact (fockNorm_sub_le hφ hp hF.1.continuous hG.1.continuous).trans (add_le_add hFn hGn)
  refine ⟨_, ⟨hF.1.sub hG.1, hle.trans_lt ENNReal.ofReal_lt_top⟩, hle, fun s ↦ ?_⟩
  change (F s - G s) * _ = b s - b' s
  rw [sub_mul, hFs, hGs]

private lemma smul_mem_traceBall {A : Set (Cn n)} {R : ℝ} (c : ℂ)
    {b : lp (fun _ : A ↦ ℂ) p} (h : b ∈ traceBall φ p A R) :
    c • b ∈ traceBall φ p A (‖c‖ * R) := by
  obtain ⟨F, hF, hFn, hFs⟩ := h
  have hle : fockNorm φ p (fun z ↦ c * F z) ≤ ENNReal.ofReal (‖c‖ * R) := by
    rw [fockNorm_const_mul, ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm]
    exact mul_le_mul_right hFn _
  refine ⟨_, ⟨hF.1.const_mul c, hle.trans_lt ENNReal.ofReal_lt_top⟩, hle, fun s ↦ ?_⟩
  rw [mul_assoc, hFs, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

private lemma zero_mem_traceBall (φ : Cn n → ℝ) (p : ℝ≥0∞) (A : Set (Cn n)) :
    (0 : lp (fun _ : A ↦ ℂ) p) ∈ traceBall φ p A 0 := by
  have h0 : fockNorm φ p (fun _ : Cn n ↦ (0 : ℂ)) = 0 := by
    have := fockNorm_const_mul φ p 0 (fun _ : Cn n ↦ (0 : ℂ))
    simpa only [mul_zero, eNorm_zero, zero_mul] using this
  refine ⟨fun _ ↦ 0, ⟨differentiable_const 0, ?_⟩, ?_, fun s ↦ by simp⟩
  · simp [h0]
  · simp [h0]

/-- The cover of `ℓ^p` by the closures of the traces of the balls. -/
private lemma iUnion_closure_traceBall [Fact (1 ≤ p)] {A : Set (Cn n)}
    (h : IsInterpolatingSeq φ p A) : ⋃ N : ℕ, closure (traceBall φ p A N) = univ := by
  classical
  refine eq_univ_of_forall fun b ↦ mem_iUnion.2 ?_
  set a : Cn n → ℂ := fun z ↦ if hz : z ∈ A then b ⟨z, hz⟩ * (Real.exp (φ z) : ℂ) else 0
  have ha (s : A) : a s * (Real.exp (-φ s) : ℂ) = b s := by
    simp only [a, dite_eq_left s.property, Subtype.coe_eta]
    rw [mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one,
      mul_one]
  obtain ⟨F, hF, hFs⟩ := h a (by
    rw [seqNorm_eq_lpSum]
    simp_rw [ha, ← ofReal_norm_lp]
    exact ENNReal.ofReal_lt_top)
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hF.2.ne
  refine ⟨N, subset_closure ⟨F, hF, ?_, fun s ↦ by rw [hFs s s.property, ha]⟩⟩
  rw [ENNReal.ofReal_natCast]
  exact hN.le

/-- The Baire step of the open mapping theorem: every datum is in the closure of the traces of the
functions of norm at most a constant times its norm. -/
private lemma exists_mem_closure_traceBall [Fact (1 ≤ p)] (hφ : Continuous φ) {A : Set (Cn n)}
    (h : IsInterpolatingSeq φ p A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : lp (fun _ : A ↦ ℂ) p, b ∈ closure (traceBall φ p A (C * ‖b‖)) := by
  have hp : 1 ≤ p := Fact.out
  obtain ⟨N, b₀, hb₀⟩ := nonempty_interior_of_iUnion_of_closed (fun _ ↦ isClosed_closure)
    (iUnion_closure_traceBall h)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior b₀ hb₀
  have hsmall (b : lp (fun _ : A ↦ ℂ) p) (hb : ‖b‖ < r) :
      b ∈ closure (traceBall φ p A (N + N)) := by
    have h1 := interior_subset (hball (show b₀ + b ∈ ball b₀ r by simpa using hb))
    have h0 := interior_subset (hball (mem_ball_self hr))
    have := map_mem_closure₂ (f := fun x y : lp (fun _ : A ↦ ℂ) p ↦ x - y)
      (u := traceBall φ p A (N + N)) continuous_sub h1 h0 fun x hx y hy ↦
        sub_mem_traceBall hφ hp N.cast_nonneg N.cast_nonneg hx hy
    rwa [add_sub_cancel_left] at this
  refine ⟨4 * N / r, by positivity, fun b ↦ ?_⟩
  rcases eq_or_ne b 0 with rfl | hb
  · rw [norm_zero, mul_zero]
    exact subset_closure (zero_mem_traceBall φ p A)
  have _ : 0 < ‖b‖ := norm_pos_iff.2 hb
  set t : ℝ := r / (2 * ‖b‖) with ht
  have ht0 : 0 < t := by positivity
  have htb : ‖(t : ℂ) • b‖ < r := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le, ht]
    field_simp
    norm_num
  have := map_mem_closure (f := fun x : lp (fun _ : A ↦ ℂ) p ↦ (t : ℂ)⁻¹ • x)
    (t := traceBall φ p A (4 * N / r * ‖b‖)) (continuous_const_smul _) (hsmall _ htb)
    fun x hx ↦ by
      have h1 := smul_mem_traceBall (t : ℂ)⁻¹ hx
      have h2 : ‖(t : ℂ)⁻¹‖ * (N + N) = 4 * N / r * ‖b‖ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ht0.le, ht]
        field_simp
        ring
      rwa [h2] at h1
  rwa [inv_smul_smul₀ (ofReal_ne_zero.2 ht0.ne')] at this

/-- The iteration of the open mapping theorem. -/
private lemma exists_mem_traceBall [Fact (1 ≤ p)] (hφ : IsWeight m M φ) {A : Set (Cn n)} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ b : lp (fun _ : A ↦ ℂ) p, b ∈ closure (traceBall φ p A (C * ‖b‖)))
    (b : lp (fun _ : A ↦ ℂ) p) : b ∈ traceBall φ p A (2 * C * ‖b‖) := by
  have hp : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have happrox (c : lp (fun _ : A ↦ ℂ) p) : ∃ F : Cn n → ℂ, MemFock φ p F ∧
      fockNorm φ p F ≤ ENNReal.ofReal (C * ‖c‖) ∧ ∃ d : lp (fun _ : A ↦ ℂ) p,
        ‖d‖ ≤ ‖c‖ / 2 ∧ ∀ s : A, F s * (Real.exp (-φ s) : ℂ) = c s - d s := by
    rcases eq_or_ne c 0 with rfl | hc
    · obtain ⟨F, hF, hFn, hFs⟩ := zero_mem_traceBall φ p A
      refine ⟨F, hF, by simpa using hFn, 0, by simp, fun s ↦ by rw [hFs]; exact (sub_zero _).symm⟩
    obtain ⟨e, ⟨F, hF, hFn, hFs⟩, he⟩ :=
      Metric.mem_closure_iff.1 (h c) (‖c‖ / 2) (half_pos (norm_pos_iff.2 hc))
    refine ⟨F, hF, hFn, c - e, ?_, fun s ↦ ?_⟩
    · rw [← dist_eq_norm]; exact he.le
    · rw [hFs, lp.coeFn_sub, Pi.sub_apply, sub_sub_cancel]
  choose F hF hFn d hd hFs using happrox
  set c : ℕ → lp (fun _ : A ↦ ℂ) p := fun k ↦ d^[k] b
  have hc (k : ℕ) : c (k + 1) = d (c k) := Function.iterate_succ_apply' d k b
  have hcn (k : ℕ) : ‖c k‖ ≤ ‖b‖ * (1 / 2) ^ k := by
    induction k with
    | zero => simp [c]
    | succ k ih =>
      rw [hc, pow_succ]
      exact (hd _).trans (by linarith)
  have hsum : ∑' k, fockNorm φ p (F (c k)) ≤ ENNReal.ofReal (2 * C * ‖b‖) := by
    refine (tsum_le_tsum fun k ↦ (hFn _).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hcn k) hC))).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      ((summable_geometric_two.mul_left _).mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_geometric_two]
    ring_nf
  obtain ⟨G, hG, hGn, hGs⟩ := exists_memFock_tsum hφ hp (fun k ↦ hF (c k))
    (hsum.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨G, hG, hGn.trans hsum, fun s ↦ ?_⟩
  have h1 : HasSum (fun k ↦ F (c k) s * (Real.exp (-φ s) : ℂ)) (G s * (Real.exp (-φ s) : ℂ)) :=
    (hGs s).mul_right _
  have h2 : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, F (c k) s * (Real.exp (-φ s) : ℂ)) atTop
      (𝓝 (b s)) := by
    have h3 (N : ℕ) : ∑ k ∈ Finset.range N, F (c k) s * (Real.exp (-φ s) : ℂ) =
        b s - c N s := by
      simp_rw [hFs, ← hc]
      exact Finset.sum_range_sub' (fun k ↦ c k s) N
    simp_rw [h3]
    have h4 : Tendsto (fun N ↦ c N s) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun N ↦ (lp.norm_apply_le_norm hp0 (c N) s).trans (hcn N)) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul ‖b‖
    simpa using h4.const_sub (b s)
  exact tendsto_nhds_unique h1.tendsto_sum_nat h2

/-- If `A` is interpolating for `BF^p_φ`, `1 ≤ p ≤ ∞`, the interpolating function can be chosen
with norm at most a constant times the norm of the data. -/
theorem exists_interpolation_constant (hφ : IsWeight m M φ) {A : Set (Cn n)}
    (hp : 1 ≤ p) (h : IsInterpolatingSeq φ p A) :
    ∃ C : ℝ≥0, ∀ a : Cn n → ℂ, seqNorm φ p A a < ∞ → ∃ F : Cn n → ℂ, MemFock φ p F ∧
      (∀ s ∈ A, F s = a s) ∧ fockNorm φ p F ≤ C * seqNorm φ p A a := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  obtain ⟨C, hC0, hC⟩ := exists_mem_closure_traceBall hφ.continuous h
  refine ⟨(2 * C).toNNReal, fun a ha ↦ ?_⟩
  rw [seqNorm_eq_lpSum] at ha ⊢
  set b : lp (fun _ : A ↦ ℂ) p :=
    ⟨fun s ↦ a s * (Real.exp (-φ s) : ℂ), memℓp_of_lpSum_lt_top hp0 ha⟩
  obtain ⟨F, hF, hFn, hFs⟩ := exists_mem_traceBall hφ hC0 hC b
  refine ⟨F, hF, fun s hs ↦ ?_, ?_⟩
  · exact mul_right_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos _).ne') (hFs ⟨s, hs⟩)
  · refine hFn.trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_norm_lp]
    rfl

end FH
