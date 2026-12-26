/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TauCeti.MeasureTheory.Integral.SchurTest
public import FockHypersurfaces.Omitted.ProductNorms
public import FockHypersurfaces.Omitted.InterpolationConstant
public import FockHypersurfaces.Omitted.Reproducing

/-!
# The Claim of p. 104: interpolation for products of sequences

See `blueprint/M21_Omitted.md`, part D. The proof does not use the density theorems.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace FH

variable {m M δ : ℝ} {φ₁ φ₂ : Cn 1 → ℝ} {Γ₁ Γ₂ : Set ℂ} {p : ℝ≥0∞}

private lemma lpSum_comm {ι κ : Type*} {p : ℝ≥0∞} (hp : p ≠ 0) (f : ι → κ → ℝ≥0∞) :
    lpSum p (fun i ↦ lpSum p (f i)) = lpSum p (fun j ↦ lpSum p fun i ↦ f i j) := by
  rw [← lpSum_prod hp fun x ↦ f x.1 x.2, ← lpSum_prod hp fun x : κ × ι ↦ f x.2 x.1]
  exact lpSum_equiv (Equiv.prodComm ι κ) fun x ↦ f x.2 x.1

private lemma lpSum_eq_single {ι : Type*} {p : ℝ≥0∞} (hp : p ≠ 0) (f : ι → ℝ≥0∞) (i₀ : ι)
    (h : ∀ i, i ≠ i₀ → f i = 0) : lpSum p f = f i₀ := by
  refine le_antisymm ?_ (le_lpSum hp f i₀)
  unfold lpSum
  split_ifs with hp'
  · refine iSup_le fun i ↦ ?_
    rcases eq_or_ne i i₀ with rfl | hi
    · exact le_rfl
    · simp [h i hi]
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  rw [tsum_eq_single i₀ fun i hi ↦ by rw [h i hi, ENNReal.zero_rpow_of_pos hq0], one_div,
    ENNReal.rpow_rpow_inv hq0.ne']

/-! ### The Schur test -/

/-- The Schur test for a kernel whose integrals in both variables are bounded. -/
private lemma lintegral_rpow_kernel_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] {k : X → Y → ℝ≥0∞}
    (hk : Measurable (Function.uncurry k)) {f : Y → ℝ≥0∞} (hf : Measurable f) {A : ℝ≥0∞}
    (h1 : ∀ x, ∫⁻ y, k x y ∂ν ≤ A) (h2 : ∀ y, ∫⁻ x, k x y ∂μ ≤ A) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ x, (∫⁻ y, k x y * f y ∂ν) ^ q ∂μ ≤ A ^ q * ∫⁻ y, f y ^ q ∂ν := by
  refine (TauCeti.lintegral_rpow_lintegral_mul_le hk.aemeasurable hf.aemeasurable hq
    (.of_forall h1) (.of_forall h2)).trans_eq ?_
  congr 1
  conv_lhs => arg 2; rw [← ENNReal.rpow_one A]
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]

/-! ### The exponential kernel -/

/-- The kernel `e^{-c|z - x|}`, `z ∈ ℂ`, `x ∈ ℂ¹`. -/
private noncomputable def expKernel (c : ℝ) (z : ℂ) (x : Cn 1) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-c * dist (!₂[z]) x))

private lemma measurable_expKernel (c : ℝ) : Measurable (Function.uncurry (expKernel c)) := by
  have h : Continuous fun z : ℂ ↦ (!₂[z] : Cn 1) :=
    (PiLp.continuous_toLp 2 _).comp (by fun_prop)
  exact (Real.continuous_exp.comp (continuous_const.mul
    ((h.comp continuous_fst).dist continuous_snd))).measurable.ennreal_ofReal

private lemma lintegral_exp_neg_norm_lt_top {c : ℝ} (hc : 0 < c) :
    ∫⁻ x : Cn 1, ENNReal.ofReal (Real.exp (-c * ‖x‖)) < ⊤ := by
  set K := max 1 (3 / c) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hle (x : Cn 1) : Real.exp (-c * ‖x‖) ≤ K ^ 3 * (1 + ‖x‖) ^ (-(3 : ℝ)) := by
    have h1 : 1 + ‖x‖ ≤ K * Real.exp (c * ‖x‖ / 3) := by
      have h2 := Real.add_one_le_exp (c * ‖x‖ / 3)
      have h3 : 1 ≤ K * (c / 3) := by
        have := mul_le_mul_of_nonneg_right (le_max_right 1 (3 / c)) (by positivity : 0 ≤ c / 3)
        rwa [div_mul_div_cancel₀ hc.ne', div_self three_ne_zero, ← hK] at this
      have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg x)
      have h5 := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hK1)
      linarith
    have h6 := pow_le_pow_left₀ (by positivity) h1 3
    rw [mul_pow, ← Real.exp_natCast_mul] at h6
    have h7 : ((3 : ℕ) : ℝ) * (c * ‖x‖ / 3) = c * ‖x‖ := by push_cast; ring
    rw [h7] at h6
    rw [Real.rpow_neg (by positivity), show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity), neg_mul, Real.exp_neg, ← div_eq_inv_mul,
      div_le_iff₀ (Real.exp_pos _)]
    exact h6
  have hint : Integrable fun x : Cn 1 ↦ K ^ 3 * (1 + ‖x‖) ^ (-(3 : ℝ)) := by
    refine (integrable_one_add_norm ?_).const_mul _
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    norm_num
  exact lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hle x))
    hint.lintegral_lt_top

private lemma lintegral_expKernel (c : ℝ) (z : ℂ) :
    ∫⁻ x, expKernel c z x = ∫⁻ x : Cn 1, ENNReal.ofReal (Real.exp (-c * ‖x‖)) := by
  rw [← lintegral_sub_left_eq_self (fun x : Cn 1 ↦ ENNReal.ofReal (Real.exp (-c * ‖x‖)))
    (!₂[z])]
  simp only [expKernel, dist_eq_norm]

private lemma lintegral_expKernel_left (c : ℝ) (x : Cn 1) :
    ∫⁻ z, expKernel c z x = ∫⁻ x : Cn 1, ENNReal.ofReal (Real.exp (-c * ‖x‖)) := by
  unfold expKernel
  rw [measurePreserving_cn_one.lintegral_comp_emb measurableEmbedding_cn_one
    fun y ↦ ENNReal.ofReal (Real.exp (-c * dist y x)),
    ← lintegral_sub_right_eq_self (fun x : Cn 1 ↦ ENNReal.ofReal (Real.exp (-c * ‖x‖))) x]
  simp only [dist_eq_norm]

attribute [local irreducible] expKernel

/-- The Schur test from functions on `ℂ¹` to sequences. -/
private lemma lpSum_lintegral_expKernel_le {ι : Type*} [Countable ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (c : ℝ) (ζ : ι → ℂ) {A : ℝ≥0∞}
    (h1 : ∀ z, ∫⁻ x, expKernel c z x ≤ A) (h2 : ∀ x, ∑' i, expKernel c (ζ i) x ≤ A)
    {f : Cn 1 → ℝ≥0∞} (hf : Measurable f) :
    lpSum p (fun i ↦ ∫⁻ x, expKernel c (ζ i) x * f x) ≤ A * lpInt p f := by
  unfold lpSum lpInt
  split_ifs with hp'
  · refine iSup_le fun i ↦ ?_
    refine (lintegral_mono fun x ↦ mul_le_mul_right (le_iSup f x) _).trans ?_
    rw [lintegral_mul_const (⨆ x, f x) (show Measurable fun x ↦ expKernel c (ζ i) x from
      (measurable_expKernel c).comp measurable_prodMk_left)]
    exact mul_le_mul_left (h1 _) _
  let _ : MeasurableSpace ι := ⊤
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  have hk : Measurable (Function.uncurry fun (i : ι) x ↦ expKernel c (ζ i) x) :=
    measurable_from_prod_countable_right fun i ↦ show Measurable fun x ↦ expKernel c (ζ i) x from
      (measurable_expKernel c).comp measurable_prodMk_left
  have h := lintegral_rpow_kernel_le Measure.count volume hk hf (A := A) (fun i ↦ h1 _)
    (fun x ↦ by rw [lintegral_count]; exact h2 x) hq
  rw [lintegral_count] at h
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div, ENNReal.rpow_rpow_inv hq0.ne']

/-- The Schur test from sequences to functions on `ℂ`. -/
private lemma lpInt_tsum_expKernel_le {ι : Type*} [Countable ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (c : ℝ) (ζ : ι → Cn 1) {A : ℝ≥0∞}
    (h1 : ∀ z, ∑' i, expKernel c z (ζ i) ≤ A) (h2 : ∀ x, ∫⁻ z, expKernel c z x ≤ A)
    (g : ι → ℝ≥0∞) : lpInt p (fun z ↦ ∑' i, expKernel c z (ζ i) * g i) ≤ A * lpSum p g := by
  unfold lpSum lpInt
  split_ifs with hp'
  · refine iSup_le fun z ↦ ?_
    refine (tsum_le_tsum fun i ↦ mul_le_mul_right (le_iSup g i) _).trans ?_
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left (h1 _) _
  let _ : MeasurableSpace ι := ⊤
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  have hk : Measurable (Function.uncurry fun z (i : ι) ↦ expKernel c z (ζ i)) :=
    measurable_from_prod_countable_left fun i ↦ show Measurable fun z ↦ expKernel c z (ζ i) from
      (measurable_expKernel c).comp measurable_prodMk_right
  have h := lintegral_rpow_kernel_le volume Measure.count hk (measurable_from_top (f := g))
    (A := A) (fun z ↦ by rw [lintegral_count]; exact h1 z) (fun i ↦ h2 _) hq
  simp only [lintegral_count] at h
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div, ENNReal.rpow_rpow_inv hq0.ne']

attribute [local semireducible] expKernel

/-- The sum of `e^{-c|x - γ|}` over a separated set is bounded. -/
private lemma exists_tsum_expKernel_le {c δ : ℝ} (hc : 0 < c) {Γ : Set ℂ}
    (hΓ : IsSeparated δ Γ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ x, ∑' γ : Γ, expKernel c γ x ≤ D := by
  have : Countable Γ := hΓ.countable.to_subtype
  have hδ := hΓ.1
  set I := ∫⁻ x : Cn 1, ENNReal.ofReal (Real.exp (-c * ‖x‖)) with hI
  set V := volume (ball (0 : Cn 1) (δ / 2))
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ (half_pos hδ)).ne'
  have hVtop : V ≠ ⊤ := measure_ball_lt_top.ne
  set E := ENNReal.ofReal (Real.exp (c * (δ / 2)))
  refine ⟨E * I / V, ENNReal.div_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_exp_neg_norm_lt_top hc).ne) hV0,
    fun x ↦ ?_⟩
  rw [ENNReal.le_div_iff_mul_le (.inl hV0) (.inl hVtop), ← ENNReal.tsum_mul_right]
  have hpt (γ : Γ) : expKernel c γ x * V ≤
      E * ∫⁻ y in ball (!₂[(γ : ℂ)] : Cn 1) (δ / 2), ENNReal.ofReal (Real.exp (-c * dist x y)) := by
    have hV : volume (ball (!₂[(γ : ℂ)] : Cn 1) (δ / 2)) = V := Measure.addHaar_ball_center _ _ _
    rw [← hV, ← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
    rw [expKernel, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [mem_ball] at hy
    have h1 := dist_triangle x (!₂[(γ : ℂ)]) y
    rw [dist_comm x (!₂[(γ : ℂ)]), dist_comm (!₂[(γ : ℂ)] : Cn 1) y] at h1
    nlinarith
  refine (tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right ?_ _
  have hdist (a b : ℂ) : dist (!₂[a] : Cn 1) (!₂[b]) = dist a b := by
    simp [EuclideanSpace.dist_eq, Real.sqrt_sq dist_nonneg]
  have hdisj : Pairwise (Function.onFun Disjoint fun γ : Γ ↦
      ball (!₂[(γ : ℂ)] : Cn 1) (δ / 2)) := fun a b hab ↦ ball_disjoint_ball <| by
    rw [add_halves, hdist]
    exact hΓ.2 a a.property b b.property (Subtype.coe_injective.ne hab)
  rw [← lintegral_iUnion (fun _ ↦ measurableSet_ball) hdisj]
  refine (setLIntegral_le_lintegral _ _).trans_eq ?_
  rw [hI, ← lintegral_sub_left_eq_self (fun x : Cn 1 ↦ ENNReal.ofReal (Real.exp (-c * ‖x‖))) x]
  simp only [dist_eq_norm]

/-! ### The two implications -/

private lemma eq_toLp_apply_zero (x : Cn 1) : (!₂[x 0] : Cn 1) = x := by
  ext i
  rw [Subsingleton.elim i 0]
  simp

private lemma seqNorm_zero_fun (hp : p ≠ 0) (φ : Cn 1 → ℝ) (Γ : Set ℂ) :
    seqNorm φ p (lineSet Γ) (fun _ ↦ 0) = 0 := by
  have h := lpSum_const_mul (ι := Γ) hp 0 fun _ ↦ 0
  simp only [zero_mul] at h
  rw [seqNorm_lineSet]
  simpa [weightedAbs] using h

/-- Interpolation on `Γ₁ × Γ₂` gives interpolation on `Γ₁`. -/
private lemma isInterpolatingSeq_fst (h₁ : IsWeight m M φ₁) (h₂ : IsWeight m M φ₂) (hp : p ≠ 0)
    (hne : Γ₂.Nonempty)
    (h : IsInterpolatingSeq (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂)) :
    IsInterpolatingSeq φ₁ p (lineSet Γ₁) := by
  classical
  obtain ⟨l₀, hl₀⟩ := hne
  intro a ha
  set A : Cn 2 → ℂ := fun x ↦ if x 1 = l₀ then a (!₂[x 0]) else 0
  have hA (w : ℂ) : sliceFst A w = fun x ↦ if w = l₀ then a x else 0 := by
    funext x
    simp [A, sliceFst, cnPair, eq_toLp_apply_zero]
  have hs : seqNorm (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂) A < ⊤ := by
    rw [(seqNorm_sumWeight hp φ₁ φ₂ Γ₁ Γ₂ A).2, lpSum_eq_single hp _ (⟨l₀, hl₀⟩ : Γ₂)]
    · simp only [hA, ite_true]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha
    · intro l hl
      have : (l : ℂ) ≠ l₀ := fun h ↦ hl (Subtype.ext h)
      simp only [hA, this, ite_false, seqNorm_zero_fun hp, mul_zero]
  obtain ⟨F, hF, hFs⟩ := h A hs
  refine ⟨sliceFst F l₀, hF.sliceFst h₁.continuous h₂ hp l₀, fun x hx ↦ ?_⟩
  have := hFs (cnPair (x 0, l₀)) ⟨hx, hl₀⟩
  simpa [sliceFst, A, cnPair, eq_toLp_apply_zero] using this

/-- Interpolation on `Γ₁ × Γ₂` gives interpolation on `Γ₂`. -/
private lemma isInterpolatingSeq_snd (h₁ : IsWeight m M φ₁) (h₂ : IsWeight m M φ₂) (hp : p ≠ 0)
    (hne : Γ₁.Nonempty)
    (h : IsInterpolatingSeq (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂)) :
    IsInterpolatingSeq φ₂ p (lineSet Γ₂) := by
  classical
  obtain ⟨g₀, hg₀⟩ := hne
  intro a ha
  set A : Cn 2 → ℂ := fun x ↦ if x 0 = g₀ then a (!₂[x 1]) else 0
  have hA (z : ℂ) : sliceSnd A z = fun x ↦ if z = g₀ then a x else 0 := by
    funext x
    simp [A, sliceSnd, cnPair, eq_toLp_apply_zero]
  have hs : seqNorm (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂) A < ⊤ := by
    rw [(seqNorm_sumWeight hp φ₁ φ₂ Γ₁ Γ₂ A).1, lpSum_eq_single hp _ (⟨g₀, hg₀⟩ : Γ₁)]
    · simp only [hA, ite_true]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha
    · intro z hz
      have : (z : ℂ) ≠ g₀ := fun h ↦ hz (Subtype.ext h)
      simp only [hA, this, ite_false, seqNorm_zero_fun hp, mul_zero]
  obtain ⟨F, hF, hFs⟩ := h A hs
  refine ⟨sliceSnd F g₀, hF.sliceSnd h₁ h₂.continuous hp g₀, fun x hx ↦ ?_⟩
  have := hFs (cnPair (g₀, x 0)) ⟨hg₀, hx⟩
  simpa [sliceSnd, A, cnPair, eq_toLp_apply_zero] using this

private lemma fockNorm_eq_lpInt_cn_one (hp : p ≠ 0) {φ : Cn 1 → ℝ} (hφ : Continuous φ)
    {f : Cn 1 → ℂ} (hf : Continuous f) :
    fockNorm φ p f = lpInt p (fun x ↦ ENNReal.ofReal (‖f x‖ * Real.exp (-φ x))) := by
  unfold lpInt
  split_ifs with hp'
  · rw [hp', fockNorm_top]
  rw [fockNorm, ite_eq_right hp', eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp'
    (f := fun x ↦ ‖f x‖ * Real.exp (-φ x))
    (hf.norm.mul (Real.continuous_exp.comp hφ.neg)).aestronglyMeasurable]
  simp_rw [fun x ↦ Real.eNorm_of_nonneg (r := ‖f x‖ * Real.exp (-φ x)) (by positivity)]

/-- The values of an element of `BF^p_φ` at the points of a family with `∑ e^{-c|x - ζ_i|}`
bounded are in `ℓ^p`. -/
private lemma exists_lpSum_values_le (h : IsWeight m M φ₁) (hp : 1 ≤ p) {c : ℝ} (hc : 0 < c)
    {ι : Type*} [Countable ι] (ζ : ι → Cn 1) {B : ℝ≥0}
    (hB : ∀ x, ∑' i, ENNReal.ofReal (Real.exp (-c * dist x (ζ i))) ≤ B) :
    ∃ K : ℝ≥0, ∀ f : Cn 1 → ℂ, Differentiable ℂ f →
      lpSum p (fun i ↦ weightedAbs φ₁ f (ζ i 0)) ≤ K * fockNorm φ₁ p f := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  obtain ⟨C, hC⟩ := exists_ofReal_le_lintegral_ball h (q := 1) one_pos one_pos
  set A := (∫⁻ x : Cn 1, ENNReal.ofReal (Real.exp (-c * ‖x‖))) + B
  have hAtop : A ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨(lintegral_exp_neg_norm_lt_top hc).ne, ENNReal.coe_ne_top⟩
  set E := ENNReal.ofReal (Real.exp c)
  have hKtop : (C : ℝ≥0∞) * E * A ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hAtop
  refine ⟨(C * E * A).toNNReal, fun f hf ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hKtop]
  set w : Cn 1 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖f x‖ * Real.exp (-φ₁ x))
  have hw : Measurable w := (hf.continuous.norm.mul
    (Real.continuous_exp.comp h.continuous.neg)).measurable.ennreal_ofReal
  have hpt (i : ι) : weightedAbs φ₁ f (ζ i 0) ≤
      C * E * ∫⁻ x, expKernel c (ζ i 0) x * w x := by
    have h1 := hC f hf (ζ i)
    simp only [Real.rpow_one] at h1
    rw [weightedAbs, eq_toLp_apply_zero, mul_assoc]
    refine h1.trans (mul_le_mul_right ?_ _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [expKernel, eq_toLp_apply_zero, ← mul_assoc]
    refine le_mul_of_one_le_left' ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ENNReal.one_le_ofReal,
      Real.one_le_exp_iff]
    rw [mem_ball, dist_comm] at hx
    nlinarith
  refine (lpSum_le_mul hp0 (K := C * E) hpt).trans ?_
  rw [mul_assoc (C * E : ℝ≥0∞), fockNorm_eq_lpInt_cn_one hp0 h.continuous hf.continuous]
  refine mul_le_mul_right (lpSum_lintegral_expKernel_le hp c (fun i ↦ ζ i 0) (A := A)
    (fun z ↦ (lintegral_expKernel c z).trans_le le_self_add) (fun x ↦ ?_) hw) _
  refine le_trans (le_of_eq (tsum_congr fun i ↦ ?_)) ((hB x).trans le_add_self)
  rw [expKernel, eq_toLp_apply_zero, dist_comm]

private lemma ofReal_norm_mul_eq (a : ℂ) (r : ℝ) :
    ENNReal.ofReal (‖a‖ * r) = ‖a‖ₑ * ENNReal.ofReal r := by
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]

private lemma ofReal_norm_tsum_mul_le {ι : Type*} (f : ι → ℂ) (r : ℝ) :
    ‖∑' i, f i‖ₑ * ENNReal.ofReal r ≤ ∑' i, ENNReal.ofReal (‖f i‖ * r) := by
  simp_rw [ofReal_norm_mul_eq]
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (eNorm_tsum_le_tsum_eNorm) _

/-- The series `∑ u_i(z) G_i(w)` converges locally uniformly. -/
private lemma differentiable_tsum_tensor (h₁ : IsWeight m M φ₁) (h₂ : IsWeight m M φ₂)
    (hp : p ≠ 0) {c : ℝ} (hc : 0 < c) {ι : Type*} (ζ : ι → Cn 1) {B : ℝ≥0}
    (hB : ∀ x, ∑' i, ENNReal.ofReal (Real.exp (-c * dist x (ζ i))) ≤ B)
    {u G : ι → Cn 1 → ℂ} (hu : ∀ i, Differentiable ℂ (u i))
    (hub : ∀ i z, ‖u i z‖ * Real.exp (-φ₁ z) ≤ B * Real.exp (-c * dist z (ζ i)))
    (hG : ∀ i, MemFock φ₂ p (G i)) (hs : lpSum p (fun i ↦ fockNorm φ₂ p (G i)) < ⊤) :
    Differentiable ℂ fun x : Cn 2 ↦ ∑' i, u i (!₂[x 0]) * G i (!₂[x 1]) := by
  obtain ⟨C, hC⟩ := exists_weightedAbs_le_fockNorm h₂ hp
  set T := lpSum p fun i ↦ fockNorm φ₂ p (G i)
  set D : ℝ := (C * T).toReal
  have hGb (i : ι) (w : Cn 1) : ‖G i w‖ * Real.exp (-φ₂ w) ≤ D := by
    have h := (hC (G i) (hG i).1 (w 0)).trans
      (mul_le_mul_right (le_lpSum hp (fun i ↦ fockNorm φ₂ p (G i)) i) _)
    rw [weightedAbs, eq_toLp_apply_zero] at h
    exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.coe_ne_top hs.ne)).1 h
  have hsum : Summable fun i ↦ Real.exp (-c * dist 0 (ζ i)) := by
    have h := ENNReal.summable_toReal ((hB 0).trans_lt ENNReal.coe_lt_top).ne
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
  have hterm (i : ι) (x : Cn 2) : ‖u i (!₂[x 0]) * G i (!₂[x 1])‖ ≤
      B * D * Real.exp (φ₁ (!₂[x 0]) + φ₂ (!₂[x 1]) + c * ‖(!₂[x 0] : Cn 1)‖) *
        Real.exp (-c * dist 0 (ζ i)) := by
    have h1 := hub i (!₂[x 0])
    have h2 := hGb i (!₂[x 1])
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1 h2
    have h3 : Real.exp (-c * dist (!₂[x 0]) (ζ i)) ≤
        Real.exp (c * ‖(!₂[x 0] : Cn 1)‖) * Real.exp (-c * dist 0 (ζ i)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h := dist_triangle (0 : Cn 1) (!₂[x 0]) (ζ i)
      rw [dist_zero_left (!₂[x 0] : Cn 1)] at h
      nlinarith
    rw [norm_mul]
    refine (mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h3 B.coe_nonneg) (Real.exp_pos _).le)) h2 (norm_nonneg _)
      (by positivity)).trans_eq ?_
    rw [Real.exp_add, Real.exp_add]
    ring
  have h0 (i : Fin 2) : Continuous fun x : Cn 2 ↦ (!₂[x i] : Cn 1) :=
    (PiLp.continuous_toLp 2 _).comp (by fun_prop)
  have hlu : TendstoLocallyUniformly
      (fun (t : Finset ι) (x : Cn 2) ↦ ∑ i ∈ t, u i (!₂[x 0]) * G i (!₂[x 1]))
      (fun x ↦ ∑' i, u i (!₂[x 0]) * G i (!₂[x 1])) atTop := by
    refine tendstoLocallyUniformly_iff_forall_isCompact.2 fun K hK ↦ ?_
    have hb : Continuous fun x : Cn 2 ↦
        B * D * Real.exp (φ₁ (!₂[x 0]) + φ₂ (!₂[x 1]) + c * ‖(!₂[x 0] : Cn 1)‖) :=
      continuous_const.mul <| Real.continuous_exp.comp <|
        ((h₁.continuous.comp (h0 0)).add (h₂.continuous.comp (h0 1))).add
          (continuous_const.mul (h0 0).norm)
    obtain ⟨E, hE⟩ := hK.bddAbove_image hb.continuousOn
    refine tendstoUniformlyOn_tsum (hsum.mul_left E) fun i x hx ↦ (hterm i x).trans ?_
    exact mul_le_mul_of_nonneg_right (hE (mem_image_of_mem _ hx)) (Real.exp_pos _).le
  refine differentiableOn_univ.1 ((tendstoLocallyUniformlyOn_univ.2
    hlu).differentiableOn_of_locallyCompactSpace (Eventually.of_forall fun t ↦ ?_) isOpen_univ)
  exact (Differentiable.fun_sum fun i _ ↦ differentiable_tensor (hu i) (hG i).1).differentiableOn

/-- The series `∑ u_i(z) G_i(w)`, with `u_i` concentrated at `ζ_i` and `∑ ‖G_i‖ < ∞` in `ℓ^p`. -/
private lemma exists_tsum_tensor (h₁ : IsWeight m M φ₁) (h₂ : IsWeight m M φ₂) (hp : 1 ≤ p)
    {c : ℝ} (hc : 0 < c) {ι : Type*} [Countable ι] (ζ : ι → Cn 1) {B : ℝ≥0}
    (hB : ∀ x, ∑' i, ENNReal.ofReal (Real.exp (-c * dist x (ζ i))) ≤ B)
    {u G : ι → Cn 1 → ℂ} (hu : ∀ i, Differentiable ℂ (u i))
    (hub : ∀ i z, ‖u i z‖ * Real.exp (-φ₁ z) ≤ B * Real.exp (-c * dist z (ζ i)))
    (hG : ∀ i, MemFock φ₂ p (G i)) (hs : lpSum p (fun i ↦ fockNorm φ₂ p (G i)) < ⊤) :
    ∃ H : Cn 2 → ℂ, MemFock (sumWeight φ₁ φ₂) p H ∧
      (∀ w x, sliceFst H w x = ∑' i, u i x * G i (!₂[w])) ∧
      fockNorm (sumWeight φ₁ φ₂) p H ≤
        B * ((∫⁻ x : Cn 1, ENNReal.ofReal (Real.exp (-c * ‖x‖))) + B) *
          lpSum p fun i ↦ fockNorm φ₂ p (G i) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set H : Cn 2 → ℂ := fun x ↦ ∑' i, u i (!₂[x 0]) * G i (!₂[x 1]) with hH
  have hHd : Differentiable ℂ H :=
    differentiable_tsum_tensor h₁ h₂ hp0 hc ζ hB hu hub hG hs
  have hslice (w : ℂ) (x : Cn 1) : sliceFst H w x = ∑' i, u i x * G i (!₂[w]) := by
    simp [hH, sliceFst, cnPair, eq_toLp_apply_zero]
  set A := (∫⁻ x : Cn 1, ENNReal.ofReal (Real.exp (-c * ‖x‖))) + B
  have hAtop : A ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨(lintegral_exp_neg_norm_lt_top hc).ne, ENNReal.coe_ne_top⟩
  set g : ι → ℂ → ℝ≥0∞ := fun i ↦ weightedAbs φ₂ (G i)
  have hg (i : ι) : Measurable (g i) := measurable_weightedAbs h₂.continuous (hG i).1.continuous
  have hpt (w z : ℂ) : expWeight φ₂ w * weightedAbs φ₁ (sliceFst H w) z ≤
      B * ∑' i, expKernel c z (ζ i) * g i w := by
    rw [weightedAbs, hslice, expWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm,
      mul_right_comm, mul_assoc, ofReal_norm_mul_eq, ← ENNReal.tsum_mul_left]
    refine (ofReal_norm_tsum_mul_le _ _).trans (tsum_le_tsum fun i ↦ ?_)
    have h := mul_le_mul (hub i (!₂[z])) (le_refl (‖G i (!₂[w])‖ * Real.exp (-φ₂ (!₂[w]))))
      (by positivity) (by positivity)
    refine (ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ h)).trans_eq ?_
    · rw [norm_mul]; ring
    · rw [expKernel, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul B.coe_nonneg, mul_assoc]
      rfl
  have hle : fockNorm (sumWeight φ₁ φ₂) p H ≤ B * A * lpSum p fun i ↦ fockNorm φ₂ p (G i) := by
    rw [(fockNorm_sumWeight hp0 h₁.continuous h₂.continuous hHd.continuous).1]
    have h1 (w : ℂ) : expWeight φ₂ w * fockNorm φ₁ p (sliceFst H w) ≤
        B * A * lpSum p fun i ↦ g i w := by
      rw [fockNorm_eq_lpInt hp0 h₁.continuous (differentiable_sliceFst hHd w).continuous,
        ← lpInt_const_mul hp0 (c := expWeight φ₂ w) ENNReal.ofReal_ne_top, mul_assoc]
      refine (lpInt_le_mul hp0 ENNReal.coe_ne_top (hpt w)).trans (mul_le_mul_right ?_ _)
      exact lpInt_tsum_expKernel_le hp c ζ (A := A) (fun z ↦ (hB _).trans le_add_self)
        (fun x ↦ (lintegral_expKernel_left c x).trans_le le_self_add) _
    refine (lpInt_le_mul hp0 (ENNReal.mul_ne_top ENNReal.coe_ne_top hAtop) h1).trans_eq ?_
    rw [lpInt_lpSum hp0 hg]
    congr 2
    funext i
    rw [fockNorm_eq_lpInt hp0 h₂.continuous (hG i).1.continuous]
  exact ⟨H, ⟨hHd, hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hAtop.lt_top) hs)⟩, hslice, hle⟩

/-- The norm of the data of the second family of interpolation problems. -/
private lemma lpSum_data_le (hp : p ≠ 0) {ι : Type*} (ζ : ι → Cn 1) (F : Γ₂ → Cn 1 → ℂ)
    (hF : ∀ l, Differentiable ℂ (F l)) (g : ι → Cn 1 → ℂ)
    (hg : ∀ i (l : Γ₂), g i (!₂[(l : ℂ)]) = F l (ζ i) * (Real.exp (-φ₁ (ζ i)) : ℂ))
    {Kζ C₁ : ℝ≥0} (hKζ : ∀ f : Cn 1 → ℂ, Differentiable ℂ f →
      lpSum p (fun i ↦ weightedAbs φ₁ f (ζ i 0)) ≤ Kζ * fockNorm φ₁ p f)
    {n : Γ₂ → ℝ≥0∞} (hFn : ∀ l, fockNorm φ₁ p (F l) ≤ C₁ * n l) :
    lpSum p (fun i ↦ seqNorm φ₂ p (lineSet Γ₂) (g i)) ≤
      Kζ * C₁ * lpSum p fun l : Γ₂ ↦ expWeight φ₂ l * n l := by
  have h (i : ι) : seqNorm φ₂ p (lineSet Γ₂) (g i) =
      lpSum p (fun l : Γ₂ ↦ expWeight φ₂ l * weightedAbs φ₁ (F l) (ζ i 0)) := by
    rw [seqNorm_lineSet]
    refine congrArg _ (funext fun l ↦ ?_)
    rw [weightedAbs, weightedAbs, hg, eq_toLp_apply_zero, expWeight,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (Real.exp (-φ₂ (!₂[(l : ℂ)])))]
  simp_rw [h]
  rw [lpSum_comm hp]
  refine lpSum_le_mul hp fun l ↦ ?_
  rw [lpSum_const_mul hp, mul_left_comm (Kζ * C₁ : ℝ≥0∞), mul_assoc (Kζ : ℝ≥0∞)]
  exact mul_le_mul_right ((hKζ _ (hF l)).trans (mul_le_mul_right (hFn l) _)) _

/-- The error of one step is at most half of the norm of the data. -/
private lemma seqNorm_sub_le_half (hΓ₁ : IsSeparated δ Γ₁) (hp : 1 ≤ p) (a H : Cn 2 → ℂ)
    (F : Γ₂ → Cn 1 → ℂ) (hF : ∀ l, MemFock φ₁ p (F l))
    (hFs : ∀ l : Γ₂, ∀ s ∈ lineSet Γ₁, F l s = sliceFst a l s) {C₁ : ℝ≥0} {n : Γ₂ → ℝ≥0∞}
    (hFn : ∀ l, fockNorm φ₁ p (F l) ≤ C₁ * n l) {N : ℝ≥0∞}
    (hN : N = lpSum p fun l : Γ₂ ↦ expWeight φ₂ l * n l) {c η : ℝ} {A : ℝ≥0∞}
    (hA1 : ∀ z, ∫⁻ x, expKernel c z x ≤ A) (hA2 : ∀ x, ∑' γ : Γ₁, expKernel c γ x ≤ A)
    (hsmall : ENNReal.ofReal η * A * C₁ ≤ 2⁻¹) (hφ₁ : Continuous φ₁)
    (herr : ∀ (l : Γ₂) (γ : Γ₁),
      ENNReal.ofReal
        (‖F l (!₂[(γ : ℂ)]) - sliceFst H l (!₂[(γ : ℂ)])‖ * Real.exp (-φ₁ (!₂[(γ : ℂ)]))) ≤
        ENNReal.ofReal η * ∫⁻ x, ENNReal.ofReal
          (Real.exp (-c * dist (!₂[(γ : ℂ)]) x) * (‖F l x‖ * Real.exp (-φ₁ x)))) :
    seqNorm (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂) (fun x ↦ a x - H x) ≤ N / 2 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have : Countable Γ₁ := hΓ₁.countable.to_subtype
  have h1 (l : Γ₂) : seqNorm φ₁ p (lineSet Γ₁) (sliceFst (fun x ↦ a x - H x) l) ≤
      2⁻¹ * n l := by
    set w : Cn 1 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖F l x‖ * Real.exp (-φ₁ x))
    have hw : Measurable w := ((hF l).1.continuous.norm.mul
      (Real.continuous_exp.comp hφ₁.neg)).measurable.ennreal_ofReal
    have h2 (γ : Γ₁) : weightedAbs φ₁ (sliceFst (fun x ↦ a x - H x) l) γ ≤
        ENNReal.ofReal η * ∫⁻ x, expKernel c γ x * w x := by
      have h3 : sliceFst (fun x ↦ a x - H x) l (!₂[(γ : ℂ)]) =
          F l (!₂[(γ : ℂ)]) - sliceFst H l (!₂[(γ : ℂ)]) := by
        rw [hFs l _ (show (!₂[(γ : ℂ)]) ∈ lineSet Γ₁ by simp [lineSet, γ.property])]
        rfl
      rw [weightedAbs, h3]
      refine (herr l γ).trans_eq (congrArg _ (lintegral_congr fun x ↦ ?_))
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      rfl
    rw [seqNorm_lineSet]
    refine (lpSum_le_mul hp0 h2).trans ?_
    refine (mul_le_mul_right (lpSum_lintegral_expKernel_le hp c (fun γ : Γ₁ ↦ (γ : ℂ))
      hA1 hA2 hw) _).trans ?_
    rw [← fockNorm_eq_lpInt_cn_one hp0 hφ₁ (hF l).1.continuous]
    refine (mul_le_mul_right (mul_le_mul_right (hFn l) _) _).trans ?_
    rw [← mul_assoc A, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_left hsmall _
  rw [(seqNorm_sumWeight hp0 φ₁ φ₂ Γ₁ Γ₂ _).2, hN, ENNReal.div_eq_inv_mul]
  refine lpSum_le_mul hp0 fun l ↦ ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (h1 l) _

private lemma half_of_eta (A : ℝ≥0∞) (C : ℝ≥0) (hA : A ≠ ⊤) :
    ENNReal.ofReal (1 / (2 * (A.toReal * C + 1))) * A * C ≤ 2⁻¹ := by
  have h : ENNReal.ofReal (1 / (2 * (A.toReal * C + 1))) * A * C =
      ENNReal.ofReal (1 / (2 * (A.toReal * C + 1)) * A.toReal * C) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hA, ENNReal.ofReal_coe_nnreal]
  rw [h, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc, one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) two_pos]
  linarith

/-- The solutions of the interpolation problems on `Γ₂`. -/
private lemma exists_coefficients (hp : p ≠ 0) {ι : Type*} (ζ : ι → Cn 1) (F : Γ₂ → Cn 1 → ℂ)
    (hF : ∀ l, Differentiable ℂ (F l)) {Kζ C₁ C₂ : ℝ≥0} {n : Γ₂ → ℝ≥0∞}
    (hFn : ∀ l, fockNorm φ₁ p (F l) ≤ C₁ * n l)
    (hKζ : ∀ f : Cn 1 → ℂ, Differentiable ℂ f →
      lpSum p (fun i ↦ weightedAbs φ₁ f (ζ i 0)) ≤ Kζ * fockNorm φ₁ p f)
    (hC₂ : ∀ a : Cn 1 → ℂ, seqNorm φ₂ p (lineSet Γ₂) a < ⊤ → ∃ F : Cn 1 → ℂ, MemFock φ₂ p F ∧
      (∀ s ∈ lineSet Γ₂, F s = a s) ∧ fockNorm φ₂ p F ≤ C₂ * seqNorm φ₂ p (lineSet Γ₂) a)
    (hN : (lpSum p fun l : Γ₂ ↦ expWeight φ₂ l * n l) < ⊤) :
    ∃ G : ι → Cn 1 → ℂ, (∀ i, MemFock φ₂ p (G i)) ∧
      (∀ i (l : Γ₂), G i (!₂[(l : ℂ)]) = F l (ζ i) * (Real.exp (-φ₁ (ζ i)) : ℂ)) ∧
      lpSum p (fun i ↦ fockNorm φ₂ p (G i)) ≤
        C₂ * (Kζ * C₁ * lpSum p fun l : Γ₂ ↦ expWeight φ₂ l * n l) := by
  classical
  set g : ι → Cn 1 → ℂ := fun i y ↦
    if h : y 0 ∈ Γ₂ then F ⟨y 0, h⟩ (ζ i) * (Real.exp (-φ₁ (ζ i)) : ℂ) else 0
  have hg (i : ι) (l : Γ₂) :
      g i (!₂[(l : ℂ)]) = F l (ζ i) * (Real.exp (-φ₁ (ζ i)) : ℂ) := by
    simp [g, l.property]
  have hgs := lpSum_data_le (φ₂ := φ₂) hp ζ F hF g hg hKζ hFn
  have hgfin (i : ι) : seqNorm φ₂ p (lineSet Γ₂) (g i) < ⊤ :=
    ((le_lpSum hp _ i).trans hgs).trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top) hN)
  choose G hG hGs hGn using fun i ↦ hC₂ _ (hgfin i)
  refine ⟨G, hG, fun i l ↦ ?_, (lpSum_le_mul hp hGn).trans (mul_le_mul_right hgs _)⟩
  rw [hGs i _ (show (!₂[(l : ℂ)]) ∈ lineSet Γ₂ by simp [lineSet, l.property]), hg]

/-- The exponential factors of the coefficients cancel. -/
private lemma sliceFst_eq_of_weights {ι : Type*} (ζ : ι → Cn 1) (e G : ι → Cn 1 → ℂ)
    {f : Cn 1 → ℂ} {H : Cn 2 → ℂ} {w : ℂ}
    (hslice : ∀ x, sliceFst H w x = ∑' i, (Real.exp (φ₁ (ζ i)) : ℂ) * e i x * G i (!₂[w]))
    (hg : ∀ i, G i (!₂[w]) = f (ζ i) * (Real.exp (-φ₁ (ζ i)) : ℂ)) (x : Cn 1) :
    sliceFst H w x = ∑' i, f (ζ i) * e i x := by
  rw [hslice]
  refine tsum_congr fun i ↦ ?_
  have : (Real.exp (φ₁ (ζ i)) : ℂ) * (Real.exp (-φ₁ (ζ i)) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
  rw [hg]
  linear_combination (f (ζ i) * e i x) * this

private lemma norm_exp_mul_le {ι : Type*} (ζ : ι → Cn 1) (e : ι → Cn 1 → ℂ) {c : ℝ} {B : ℝ≥0}
    (heb : ∀ i z, ‖e i z‖ * Real.exp (φ₁ (ζ i) - φ₁ z) ≤ B * Real.exp (-c * dist z (ζ i)))
    {i : ι} {z : Cn 1} :
    ‖(Real.exp (φ₁ (ζ i)) : ℂ) * e i z‖ * Real.exp (-φ₁ z) ≤
      B * Real.exp (-c * dist z (ζ i)) := by
  refine le_of_eq_of_le ?_ (heb i z)
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sub_eq_add_neg,
    Real.exp_add]
  ring

private lemma exists_step_aux (h₁ : IsWeight m M φ₁) (h₂ : IsWeight m M φ₂)
    (hΓ₁ : IsSeparated δ Γ₁) (hp : 1 ≤ p) {c : ℝ} (hc : 0 < c) {ι : Type*} [Countable ι]
    (ζ : ι → Cn 1) (e : ι → Cn 1 → ℂ) {B C₁ C₂ Kζ : ℝ≥0}
    (he : ∀ i, Differentiable ℂ (e i))
    (heb : ∀ i z, ‖e i z‖ * Real.exp (φ₁ (ζ i) - φ₁ z) ≤ B * Real.exp (-c * dist z (ζ i)))
    (hB : ∀ z, ∑' i, ENNReal.ofReal (Real.exp (-c * dist z (ζ i))) ≤ B)
    {η : ℝ} {A : ℝ≥0∞} (hA1 : ∀ z, ∫⁻ x, expKernel c z x ≤ A)
    (hA2 : ∀ x, ∑' γ : Γ₁, expKernel c γ x ≤ A)
    (hsmall : ENNReal.ofReal η * A * C₁ ≤ 2⁻¹)
    (herr : ∀ F : Cn 1 → ℂ, MemFock φ₁ ⊤ F → ∀ z,
      ENNReal.ofReal (‖F z - ∑' i, F (ζ i) * e i z‖ * Real.exp (-φ₁ z)) ≤
        ENNReal.ofReal η * ∫⁻ x, ENNReal.ofReal
          (Real.exp (-c * dist z x) * (‖F x‖ * Real.exp (-φ₁ x))))
    (hC₁ : ∀ a : Cn 1 → ℂ, seqNorm φ₁ p (lineSet Γ₁) a < ⊤ → ∃ F : Cn 1 → ℂ, MemFock φ₁ p F ∧
      (∀ s ∈ lineSet Γ₁, F s = a s) ∧ fockNorm φ₁ p F ≤ C₁ * seqNorm φ₁ p (lineSet Γ₁) a)
    (hC₂ : ∀ a : Cn 1 → ℂ, seqNorm φ₂ p (lineSet Γ₂) a < ⊤ → ∃ F : Cn 1 → ℂ, MemFock φ₂ p F ∧
      (∀ s ∈ lineSet Γ₂, F s = a s) ∧ fockNorm φ₂ p F ≤ C₂ * seqNorm φ₂ p (lineSet Γ₂) a)
    (hKζ : ∀ f : Cn 1 → ℂ, Differentiable ℂ f →
      lpSum p (fun i ↦ weightedAbs φ₁ f (ζ i 0)) ≤ Kζ * fockNorm φ₁ p f)
    (a : Cn 2 → ℂ) (ha : seqNorm (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂) a < ⊤) :
    ∃ G : Cn 2 → ℂ, MemFock (sumWeight φ₁ φ₂) p G ∧
      fockNorm (sumWeight φ₁ φ₂) p G ≤
        (B * ((∫⁻ x : Cn 1, ENNReal.ofReal (Real.exp (-c * ‖x‖))) + B) * C₂ *
          Kζ * C₁ : ℝ≥0∞).toNNReal * seqNorm (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂) a ∧
      seqNorm (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂) (fun x ↦ a x - G x) ≤
        seqNorm (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂) a / 2 := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set N := seqNorm (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂) a
  set n : Γ₂ → ℝ≥0∞ := fun l ↦ seqNorm φ₁ p (lineSet Γ₁) (sliceFst a l)
  have hN : N = lpSum p fun l : Γ₂ ↦ expWeight φ₂ l * n l :=
    (seqNorm_sumWeight hp0 φ₁ φ₂ Γ₁ Γ₂ a).2
  have hn (l : Γ₂) : n l < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h ↦ ha.not_ge ?_
    have h1 := le_lpSum hp0 (fun l : Γ₂ ↦ expWeight φ₂ l * n l) l
    rwa [h, ENNReal.mul_top (by simp [expWeight, Real.exp_pos]), ← hN] at h1
  choose F hF hFs hFn using fun l : Γ₂ ↦ hC₁ _ (hn l)
  obtain ⟨G, hG, hg, hGsum⟩ := exists_coefficients (φ₁ := φ₁) hp0 ζ F (fun l ↦ (hF l).1) hFn hKζ
    hC₂ (hN ▸ ha)
  rw [← hN] at hGsum
  set u : ι → Cn 1 → ℂ := fun i z ↦ (Real.exp (φ₁ (ζ i)) : ℂ) * e i z
  have hub (i : ι) (z : Cn 1) := norm_exp_mul_le (φ₁ := φ₁) (i := i) (z := z) ζ e heb
  have hCN : (C₂ : ℝ≥0∞) * (Kζ * C₁ * N) < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top) ha)
  obtain ⟨H, hH, hslice, hHn⟩ := exists_tsum_tensor h₁ h₂ hp hc ζ hB
    (fun i ↦ (he i).const_mul _) hub hG (hGsum.trans_lt hCN)
  refine ⟨H, hH, hHn.trans ?_, ?_⟩
  · have htop : (B * ((∫⁻ x : Cn 1, ENNReal.ofReal (Real.exp (-c * ‖x‖))) + B) * C₂ *
        Kζ * C₁ : ℝ≥0∞) ≠ ⊤ := by
      have := (lintegral_exp_neg_norm_lt_top hc).ne
      finiteness
    rw [ENNReal.coe_toNNReal htop]
    refine (mul_le_mul_right hGsum _).trans_eq ?_
    ring
  refine seqNorm_sub_le_half hΓ₁ hp a H F hF hFs hFn hN hA1 hA2 hsmall h₁.continuous
    fun l γ ↦ ?_
  have h1 := sliceFst_eq_of_weights (φ₁ := φ₁) (f := F l) (H := H) (w := l) ζ e G (hslice l)
    (fun i ↦ hg i l) (!₂[(γ : ℂ)])
  rw [h1]
  exact herr _ ⟨(hF l).1, fockNorm_top_lt_top_of_memFock h₁ hp0 (hF l)⟩ _

/-- One step of the interpolation on `Γ₁ × Γ₂`: the data are interpolated up to half of their
norm. -/
private lemma exists_step (h₁ : IsWeight m M φ₁) (h₂ : IsWeight m M φ₂)
    (hΓ₁ : IsSeparated δ Γ₁) (hp : 1 ≤ p)
    (i₁ : IsInterpolatingSeq φ₁ p (lineSet Γ₁)) (i₂ : IsInterpolatingSeq φ₂ p (lineSet Γ₂)) :
    ∃ K : ℝ≥0, ∀ a : Cn 2 → ℂ,
      seqNorm (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂) a < ⊤ →
      ∃ G : Cn 2 → ℂ, MemFock (sumWeight φ₁ φ₂) p G ∧
        fockNorm (sumWeight φ₁ φ₂) p G ≤
          K * seqNorm (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂) a ∧
        seqNorm (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂) (fun x ↦ a x - G x) ≤
          seqNorm (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂) a / 2 := by
  obtain ⟨C₁, hC₁⟩ := exists_interpolation_constant h₁ hp i₁
  obtain ⟨C₂, hC₂⟩ := exists_interpolation_constant h₂ hp i₂
  obtain ⟨c, hc, hrep⟩ := exists_reproducing h₁
  obtain ⟨Dγ, hDγ, hγ⟩ := exists_tsum_expKernel_le hc hΓ₁
  set A := (∫⁻ x : Cn 1, ENNReal.ofReal (Real.exp (-c * ‖x‖))) + Dγ
  have hAtop : A ≠ ⊤ := ENNReal.add_ne_top.2 ⟨(lintegral_exp_neg_norm_lt_top hc).ne, hDγ⟩
  set η : ℝ := 1 / (2 * (A.toReal * C₁ + 1))
  have hη0 : 0 < η := by positivity
  obtain ⟨ι, _, ζ, e, B, he, heb, hB, herr⟩ := hrep η hη0
  obtain ⟨Kζ, hKζ⟩ := exists_lpSum_values_le h₁ hp hc ζ hB
  refine ⟨(B * ((∫⁻ x : Cn 1, ENNReal.ofReal (Real.exp (-c * ‖x‖))) + B) * C₂ *
    Kζ * C₁).toNNReal, fun a ha ↦ ?_⟩
  exact exists_step_aux h₁ h₂ hΓ₁ hp hc ζ e he heb hB (η := η)
    (fun x ↦ (lintegral_expKernel c x).trans_le le_self_add)
    (fun x ↦ (hγ x).trans le_add_self) (half_of_eta A C₁ hAtop) herr hC₁ hC₂ hKζ a ha

/-- Point evaluations are bounded on `BF^p_φ(ℂ²)` for `φ = φ₁(z) + φ₂(w)`. -/
private lemma exists_le_fockNorm_sumWeight (h₁ : IsWeight m M φ₁) (h₂ : IsWeight m M φ₂)
    (hp : p ≠ 0) : ∃ C : ℝ≥0, ∀ F : Cn 2 → ℂ, Differentiable ℂ F → ∀ x,
      ENNReal.ofReal (‖F x‖ * Real.exp (-sumWeight φ₁ φ₂ x)) ≤
        C * fockNorm (sumWeight φ₁ φ₂) p F := by
  obtain ⟨C, hC⟩ := exists_weightedAbs_le_fockNorm h₁ hp
  obtain ⟨D, hD⟩ := exists_fockNorm_sliceFst_le h₁.continuous h₂ hp
  refine ⟨C * D, fun F hF x ↦ ?_⟩
  have h : cnPair (x 0, x 1) = x := by
    ext i
    fin_cases i <;> simp [cnPair]
  have h1 : ENNReal.ofReal (‖F x‖ * Real.exp (-sumWeight φ₁ φ₂ x)) =
      expWeight φ₂ (x 1) * weightedAbs φ₁ (sliceFst F (x 1)) (x 0) := by
    rw [expWeight, weightedAbs, ← ENNReal.ofReal_mul (Real.exp_pos _).le, sliceFst,
      show (!₂[x 0] : Cn 1) 0 = x 0 by simp, h, sumWeight, neg_add, Real.exp_add]
    ring_nf
  rw [h1, ENNReal.coe_mul, mul_assoc]
  refine (mul_le_mul_right (hC _ (differentiable_sliceFst hF _) _) _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (hD F hF _) _

private lemma ofReal_le_seqNorm (hp : p ≠ 0) (φ : Cn 2 → ℝ) (S : Set (Cn 2)) (a : Cn 2 → ℂ)
    {s : Cn 2} (hs : s ∈ S) :
    ENNReal.ofReal (‖a s‖ * Real.exp (-φ s)) ≤ seqNorm φ p S a := by
  have h : seqNorm φ p S a =
      lpSum p (fun s : S ↦ ENNReal.ofReal (‖a s‖ * Real.exp (-φ s))) := by
    unfold seqNorm lpSum
    rw [iSup_subtype']
  exact h ▸ le_lpSum hp (fun s : S ↦ ENNReal.ofReal (‖a s‖ * Real.exp (-φ s))) ⟨s, hs⟩

/-- Iteration of the step: interpolation up to half of the norm implies interpolation. -/
private lemma isInterpolatingSeq_of_step (h₁ : IsWeight m M φ₁) (h₂ : IsWeight m M φ₂)
    (hp : 1 ≤ p) {S : Set (Cn 2)} {K : ℝ≥0}
    (h : ∀ a : Cn 2 → ℂ, seqNorm (sumWeight φ₁ φ₂) p S a < ⊤ →
      ∃ G : Cn 2 → ℂ, MemFock (sumWeight φ₁ φ₂) p G ∧
        fockNorm (sumWeight φ₁ φ₂) p G ≤ K * seqNorm (sumWeight φ₁ φ₂) p S a ∧
        seqNorm (sumWeight φ₁ φ₂) p S (fun x ↦ a x - G x) ≤
          seqNorm (sumWeight φ₁ φ₂) p S a / 2) :
    IsInterpolatingSeq (sumWeight φ₁ φ₂) p S := by
  intro a ha
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set ν := seqNorm (sumWeight φ₁ φ₂) p S
  choose! G hG hGn hGs using h
  set b : ℕ → Cn 2 → ℂ := fun k ↦ (fun c x ↦ c x - G c x)^[k] a
  have hb (k : ℕ) : b (k + 1) = fun x ↦ b k x - G (b k) x := Function.iterate_succ_apply' _ k a
  have hbn (k : ℕ) : ν (b k) ≤ 2⁻¹ ^ k * ν a := by
    induction k with
    | zero => simp [b]
    | succ k ih =>
      have hk : ν (b k) < ⊤ := ih.trans_lt (ENNReal.mul_lt_top (by finiteness) ha)
      rw [hb, pow_succ', mul_assoc]
      refine (hGs _ hk).trans ?_
      rw [ENNReal.div_eq_inv_mul]
      exact mul_le_mul_right ih _
  have hbf (k : ℕ) : ν (b k) < ⊤ := (hbn k).trans_lt (ENNReal.mul_lt_top (by finiteness) ha)
  have hsum : ∑' k, fockNorm (sumWeight φ₁ φ₂) p (G (b k)) < ⊤ := by
    refine (tsum_le_tsum fun k ↦ (hGn _ (hbf k)).trans
      (mul_le_mul_right (hbn k) _)).trans_lt ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top ?_ ha)
    rw [ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_lt_top
  obtain ⟨C, hC⟩ := exists_le_fockNorm_sumWeight h₁ h₂ hp0
  obtain ⟨H, hH, -, hHs⟩ := exists_memFock_tsum_of_le
    (continuous_sumWeight h₁.continuous h₂.continuous) hp hC (fun k ↦ hG _ (hbf k)) hsum
  refine ⟨H, hH, fun s hs ↦ ?_⟩
  have h0 : Tendsto (fun k ↦ b k s) atTop (𝓝 0) := by
    set w := Real.exp (-sumWeight φ₁ φ₂ s)
    have hw : 0 < w := Real.exp_pos _
    have hle (k : ℕ) : ‖b k s‖ * w ≤ (1 / 2) ^ k * (ν a).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) ha.ne)
        ((ofReal_le_seqNorm hp0 _ S (b k) hs).trans (hbn k))
      rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_eq_one_div] at h
    refine squeeze_zero_norm (fun k ↦ (le_div_iff₀ hw).2 (hle k)) ?_
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_const (ν a).toReal).div_const w
  have h1 (N : ℕ) : ∑ k ∈ Finset.range N, G (b k) s = a s - b N s := by
    have h2 (k : ℕ) : G (b k) s = b k s - b (k + 1) s := by rw [hb]; ring
    simp_rw [h2]
    exact Finset.sum_range_sub' (fun k ↦ b k s) N
  have h3 := (hHs s).tendsto_sum_nat
  simp_rw [h1] at h3
  exact tendsto_nhds_unique h3 (by simpa using h0.const_sub (a s))

/-- **The Claim of p. 104**, interpolation, for `1 ≤ p ≤ ∞`: for `φ(z, w) = φ₁(z) + φ₂(w)`, the
product `Γ₁ × Γ₂` of sequences that are not empty, `Γ₁` uniformly separated, is interpolating if and
only if `Γ₁` and `Γ₂` are. -/
theorem claim_interpolating (h₁ : IsWeight m M φ₁) (h₂ : IsWeight m M φ₂)
    (hΓ₁ : IsSeparated δ Γ₁) (hne₁ : Γ₁.Nonempty) (hne₂ : Γ₂.Nonempty) (hp : 1 ≤ p) :
    IsInterpolatingSeq (fun x : Cn 2 ↦ φ₁ (!₂[x 0]) + φ₂ (!₂[x 1])) p (lineSeq Γ₁ fun _ ↦ Γ₂) ↔
      IsInterpolatingSeq φ₁ p (lineSet Γ₁) ∧ IsInterpolatingSeq φ₂ p (lineSet Γ₂) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine ⟨fun h ↦ ⟨isInterpolatingSeq_fst h₁ h₂ hp0 hne₂ h,
    isInterpolatingSeq_snd h₁ h₂ hp0 hne₁ h⟩, fun h ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_step h₁ h₂ hΓ₁ hp h.1 h.2
  exact isInterpolatingSeq_of_step h₁ h₂ hp hK

end FH
