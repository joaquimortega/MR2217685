/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Omitted.Discretize
public import FockHypersurfaces.Lines
public import FockHypersurfaces.Sequences.Slices

/-!
# Norms on products

For the weight `φ(z, w) = φ₁(z) + φ₂(w)` on `ℂ²`, the norms of `BF^p_φ` and of `ℓ^p_φ(Γ₁ × Γ₂)`
are iterated norms. Also: every slice of an element of `BF^p_φ` is in `BF^p`. See
`blueprint/M21_Omitted.md`, part D.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace FH

variable {p : ℝ≥0∞} {φ φ₁ φ₂ : Cn 1 → ℝ} {Γ Γ₁ Γ₂ : Set ℂ}

/-- The weight `φ₁(z) + φ₂(w)` on `ℂ²`. -/
def sumWeight (φ₁ φ₂ : Cn 1 → ℝ) : Cn 2 → ℝ :=
  fun x ↦ φ₁ (!₂[x 0]) + φ₂ (!₂[x 1])

/-- The factor `e^{-φ(z)}`. -/
def expWeight (φ : Cn 1 → ℝ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-φ !₂[z]))

/-- The function `z ↦ |f(z)| e^{-φ(z)}` on `ℂ`. -/
def weightedAbs (φ : Cn 1 → ℝ) (f : Cn 1 → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖f !₂[z]‖ * Real.exp (-φ !₂[z]))

/-- The slice `F(·, w)`. -/
def sliceFst (F : Cn 2 → ℂ) (w : ℂ) : Cn 1 → ℂ :=
  fun x ↦ F (cnPair (x 0, w))

/-- The slice `F(z, ·)`. -/
def sliceSnd (F : Cn 2 → ℂ) (z : ℂ) : Cn 1 → ℂ :=
  fun x ↦ F (cnPair (z, x 0))

/-- The `L^p` norm of a function with values in `[0, ∞]`; a supremum, not an essential supremum,
for `p = ∞`. -/
def lpInt {α : Type*} [MeasureSpace α] (p : ℝ≥0∞) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  if p = ⊤ then ⨆ x, f x else (∫⁻ x, f x ^ p.toReal) ^ (1 / p.toReal)

/-! ## Elementary properties of the iterated norms -/

/-- `lpInt` is monotone, up to a constant. -/
theorem lpInt_le_mul {α : Type*} [MeasureSpace α] (hp : p ≠ 0) {f g : α → ℝ≥0∞} {K : ℝ≥0∞}
    (hK : K ≠ ⊤) (h : ∀ x, f x ≤ K * g x) : lpInt p f ≤ K * lpInt p g := by
  unfold lpInt
  split_ifs with hp'
  · rw [ENNReal.mul_iSup]
    exact iSup_mono h
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have h2 : ∫⁻ x, f x ^ p.toReal ≤ K ^ p.toReal * ∫⁻ x, g x ^ p.toReal := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le hK)]
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    exact ENNReal.rpow_le_rpow (h x) hq0.le
  refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div, ENNReal.rpow_rpow_inv hq0.ne']

/-- Constant factors go out of `lpInt`. -/
theorem lpInt_const_mul {α : Type*} [MeasureSpace α] (hp : p ≠ 0) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (f : α → ℝ≥0∞) : lpInt p (fun x ↦ c * f x) = c * lpInt p f := by
  unfold lpInt
  split_ifs with hp'
  · rw [ENNReal.mul_iSup]
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div, ENNReal.rpow_rpow_inv hq0.ne']

/-- Constant factors go out of `lpSum`. -/
theorem lpSum_const_mul {ι : Type*} (hp : p ≠ 0) (c : ℝ≥0∞) (f : ι → ℝ≥0∞) :
    lpSum p (fun i ↦ c * f i) = c * lpSum p f := by
  unfold lpSum
  split_ifs with hp'
  · rw [ENNReal.mul_iSup]
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
    ENNReal.rpow_rpow_inv hq0.ne']

/-- The norm over a product of index sets is an iterated norm. -/
theorem lpSum_prod {ι κ : Type*} (hp : p ≠ 0) (f : ι × κ → ℝ≥0∞) :
    lpSum p f = lpSum p (fun i ↦ lpSum p fun j ↦ f (i, j)) := by
  unfold lpSum
  split_ifs with hp'
  · exact iSup_prod
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  simp_rw [one_div, ENNReal.rpow_inv_rpow hq0.ne']
  rw [tsum_prod']

/-- `lpSum` does not depend on the names of the indices. -/
theorem lpSum_equiv {ι κ : Type*} (e : ι ≃ κ) (f : κ → ℝ≥0∞) :
    lpSum p (fun i ↦ f (e i)) = lpSum p f := by
  unfold lpSum
  rw [e.iSup_comp (g := f), e.tsum_eq fun j ↦ f j ^ p.toReal]

/-- Fubini–Tonelli for `lpInt`, in the two orders. -/
theorem lpInt_prod {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)] (hp : p ≠ 0)
    {f : α × β → ℝ≥0∞} (hf : Measurable f) :
    lpInt p f = lpInt p (fun y ↦ lpInt p fun x ↦ f (x, y)) ∧
      lpInt p f = lpInt p (fun x ↦ lpInt p fun y ↦ f (x, y)) := by
  unfold lpInt
  split_ifs with hp'
  · exact ⟨iSup_prod.trans iSup_comm, iSup_prod⟩
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  simp_rw [one_div, ENNReal.rpow_inv_rpow hq0.ne']
  rw [Measure.volume_eq_prod]
  exact ⟨by rw [lintegral_prod_symm' _ (hf.pow_const _)],
    by rw [lintegral_prod _ (hf.pow_const _).aemeasurable]⟩

/-- A norm in `L^p` and a norm in `ℓ^p` commute. -/
theorem lpInt_lpSum {α ι : Type*} [MeasureSpace α] [Countable ι] (hp : p ≠ 0)
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    lpInt p (fun x ↦ lpSum p fun i ↦ f i x) = lpSum p fun i ↦ lpInt p (f i) := by
  unfold lpSum lpInt
  split_ifs with hp'
  · exact iSup_comm
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  simp_rw [one_div, ENNReal.rpow_inv_rpow hq0.ne']
  rw [lintegral_tsum fun i ↦ ((hf i).pow_const _).aemeasurable]

/-! ## The norms in one and two variables -/

/-- The weighted absolute value of a continuous function is measurable. -/
theorem measurable_weightedAbs (hφ : Continuous φ) {f : Cn 1 → ℂ} (hf : Continuous f) :
    Measurable (weightedAbs φ f) := by
  have h : Continuous fun z : ℂ ↦ (!₂[z] : Cn 1) :=
    (PiLp.continuous_toLp 2 _).comp (by fun_prop)
  exact (((hf.comp h).norm.mul
    (Real.continuous_exp.comp (hφ.comp h).neg)).measurable).ennreal_ofReal

/-- The norm of `BF^p_φ(ℂ)` as an integral over `ℂ`. -/
theorem fockNorm_eq_lpInt (hp : p ≠ 0) (hφ : Continuous φ) {f : Cn 1 → ℂ} (hf : Continuous f) :
    fockNorm φ p f = lpInt p (weightedAbs φ f) := by
  have hsurj : Function.Surjective fun z : ℂ ↦ (!₂[z] : Cn 1) := fun x ↦
    ⟨x 0, by ext i; rw [Subsingleton.elim i 0]; simp⟩
  unfold lpInt
  split_ifs with hp'
  · rw [hp', fockNorm_top]
    exact (hsurj.iSup_comp fun x ↦ ENNReal.ofReal (‖f x‖ * Real.exp (-φ x))).symm
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  rw [one_div, ← ENNReal.rpow_rpow_inv hq0.ne' (fockNorm φ p f), fockNorm_rpow hp hp' hf hφ,
    ← measurePreserving_cn_one.lintegral_comp_emb measurableEmbedding_cn_one]
  congr 1
  exact lintegral_congr fun z ↦ (ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le).symm

/-- The norm of `BF^p_φ(ℂ²)` as an integral over `ℂ × ℂ`. -/
theorem fockNorm_eq_lpInt_prod (hp : p ≠ 0) {φ : Cn 2 → ℝ} (hφ : Continuous φ) {F : Cn 2 → ℂ}
    (hF : Continuous F) : fockNorm φ p F =
      lpInt p (fun x : ℂ × ℂ ↦ ENNReal.ofReal (‖F (cnPair x)‖ * Real.exp (-φ (cnPair x)))) := by
  have hsurj : Function.Surjective cnPair := fun x ↦
    ⟨(x 0, x 1), by ext i; fin_cases i <;> simp [cnPair]⟩
  unfold lpInt
  split_ifs with hp'
  · rw [hp', fockNorm_top]
    exact (hsurj.iSup_comp fun x ↦ ENNReal.ofReal (‖F x‖ * Real.exp (-φ x))).symm
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  rw [one_div, ← ENNReal.rpow_rpow_inv hq0.ne' (fockNorm φ p F), fockNorm_rpow hp hp' hF hφ,
    ← measurePreserving_cnPair.lintegral_comp_emb measurableEmbedding_cnPair]
  congr 1
  exact lintegral_congr fun z ↦ (ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le).symm

/-- The map `(z, w) ↦ (z, w) ∈ ℂ²` is continuous. -/
theorem continuous_cnPair : Continuous cnPair :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    exacts [continuous_fst, continuous_snd])

/-- The slices `F(·, w)` of an entire function are entire. -/
theorem differentiable_sliceFst {F : Cn 2 → ℂ} (hF : Differentiable ℂ F) (w : ℂ) :
    Differentiable ℂ (sliceFst F w) := by
  refine hF.comp (differentiable_euclidean.2 fun i ↦ ?_)
  fin_cases i
  exacts [differentiable_euclidean.1 (differentiable_id (𝕜 := ℂ) (E := Cn 1)) 0,
    differentiable_const w]

/-- The slices `F(z, ·)` of an entire function are entire. -/
theorem differentiable_sliceSnd {F : Cn 2 → ℂ} (hF : Differentiable ℂ F) (z : ℂ) :
    Differentiable ℂ (sliceSnd F z) := by
  refine hF.comp (differentiable_euclidean.2 fun i ↦ ?_)
  fin_cases i
  exacts [differentiable_const z,
    differentiable_euclidean.1 (differentiable_id (𝕜 := ℂ) (E := Cn 1)) 0]

/-- The weight `φ₁(z) + φ₂(w)` is continuous. -/
theorem continuous_sumWeight (h₁ : Continuous φ₁) (h₂ : Continuous φ₂) :
    Continuous (sumWeight φ₁ φ₂) := by
  have h (i : Fin 2) : Continuous fun x : Cn 2 ↦ (!₂[x i] : Cn 1) :=
    (PiLp.continuous_toLp 2 _).comp (by fun_prop)
  exact (h₁.comp (h 0)).add (h₂.comp (h 1))

private lemma ofReal_norm_cnPair (F : Cn 2 → ℂ) (z w : ℂ) :
    ENNReal.ofReal (‖F (cnPair (z, w))‖ * Real.exp (-sumWeight φ₁ φ₂ (cnPair (z, w)))) =
      expWeight φ₂ w * weightedAbs φ₁ (sliceFst F w) z ∧
    ENNReal.ofReal (‖F (cnPair (z, w))‖ * Real.exp (-sumWeight φ₁ φ₂ (cnPair (z, w)))) =
      expWeight φ₁ z * weightedAbs φ₂ (sliceSnd F z) w := by
  simp only [expWeight, weightedAbs, sliceFst, sliceSnd, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have h : sumWeight φ₁ φ₂ (cnPair (z, w)) = φ₁ (!₂[z]) + φ₂ (!₂[w]) := by simp [sumWeight, cnPair]
  have h0 : ![z] 0 = z := rfl
  have h1 : ![w] 0 = w := rfl
  rw [h, h0, h1, neg_add, Real.exp_add]
  constructor <;> congr 1 <;> ring

/-- The norm of `BF^p_φ(ℂ²)`, `φ = φ₁(z) + φ₂(w)`, as an iterated norm, in the two orders. -/
theorem fockNorm_sumWeight (hp : p ≠ 0) (h₁ : Continuous φ₁) (h₂ : Continuous φ₂)
    {F : Cn 2 → ℂ} (hF : Continuous F) :
    fockNorm (sumWeight φ₁ φ₂) p F =
        lpInt p (fun w ↦ expWeight φ₂ w * fockNorm φ₁ p (sliceFst F w)) ∧
      fockNorm (sumWeight φ₁ φ₂) p F =
        lpInt p (fun z ↦ expWeight φ₁ z * fockNorm φ₂ p (sliceSnd F z)) := by
  have hφ := continuous_sumWeight h₁ h₂
  have hm : Measurable fun x : ℂ × ℂ ↦
      ENNReal.ofReal (‖F (cnPair x)‖ * Real.exp (-sumWeight φ₁ φ₂ (cnPair x))) :=
    ((hF.comp continuous_cnPair).norm.mul
      (Real.continuous_exp.comp (hφ.comp continuous_cnPair).neg)).measurable.ennreal_ofReal
  have h := lpInt_prod hp hm
  rw [fockNorm_eq_lpInt_prod hp hφ hF]
  have hc₁ (w : ℂ) : Continuous (sliceFst F w) :=
    hF.comp (continuous_cnPair.comp (.prodMk (by fun_prop) continuous_const))
  have hc₂ (z : ℂ) : Continuous (sliceSnd F z) :=
    hF.comp (continuous_cnPair.comp (.prodMk continuous_const (by fun_prop)))
  refine ⟨h.1.trans (congrArg _ (funext fun w ↦ ?_)),
    h.2.trans (congrArg _ (funext fun z ↦ ?_))⟩
  · rw [fockNorm_eq_lpInt hp h₁ (hc₁ w), ← lpInt_const_mul hp (c := expWeight φ₂ w)
      ENNReal.ofReal_ne_top]
    exact congrArg _ (funext fun z ↦ (ofReal_norm_cnPair F z w).1)
  · rw [fockNorm_eq_lpInt hp h₂ (hc₂ z), ← lpInt_const_mul hp (c := expWeight φ₁ z)
      ENNReal.ofReal_ne_top]
    exact congrArg _ (funext fun w ↦ (ofReal_norm_cnPair F z w).2)

/-- The norm of `ℓ^p_φ(Γ)`, `Γ ⊂ ℂ`, as a sum over `Γ`. -/
theorem seqNorm_lineSet (φ : Cn 1 → ℝ) (Γ : Set ℂ) (f : Cn 1 → ℂ) :
    seqNorm φ p (lineSet Γ) f = lpSum p (fun γ : Γ ↦ weightedAbs φ f γ) := by
  have h (x : Cn 1) : (!₂[x 0] : Cn 1) = x := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  let e : Γ ≃ lineSet Γ :=
    { toFun := fun γ ↦ ⟨!₂[(γ : ℂ)], by simp [lineSet]⟩
      invFun := fun x ↦ ⟨(x : Cn 1) 0, x.property⟩
      left_inv := fun γ ↦ by simp
      right_inv := fun x ↦ Subtype.ext (h x) }
  have : seqNorm φ p (lineSet Γ) f =
      lpSum p (fun x : lineSet Γ ↦ ENNReal.ofReal (‖f x‖ * Real.exp (-φ x))) := by
    unfold seqNorm lpSum
    rw [iSup_subtype']
  rw [this, ← lpSum_equiv e]
  rfl

/-- The norm of `ℓ^p_φ(Γ₁ × Γ₂)` as a sum over `Γ₁ × Γ₂`. -/
private lemma seqNorm_lineSeq_const (hp : p ≠ 0) (φ₁ φ₂ : Cn 1 → ℝ) (Γ₁ Γ₂ : Set ℂ)
    (F : Cn 2 → ℂ) : seqNorm (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂) F =
      lpSum p (fun γ : Γ₁ ↦ lpSum p fun l : Γ₂ ↦ ENNReal.ofReal
        (‖F (cnPair (γ, l))‖ * Real.exp (-sumWeight φ₁ φ₂ (cnPair (γ, l))))) := by
  set S := lineSeq Γ₁ fun _ ↦ Γ₂
  let e : Γ₁ × Γ₂ ≃ S :=
    { toFun := fun x ↦ ⟨cnPair (x.1, x.2), by simp [S, lineSeq, cnPair]⟩
      invFun := fun x ↦ (⟨(x : Cn 2) 0, x.property.1⟩, ⟨(x : Cn 2) 1, x.property.2⟩)
      left_inv := fun x ↦ by simp [cnPair]
      right_inv := fun x ↦ Subtype.ext (by ext i; fin_cases i <;> simp [cnPair]) }
  have : seqNorm (sumWeight φ₁ φ₂) p S F = lpSum p
      (fun x : S ↦ ENNReal.ofReal (‖F x‖ * Real.exp (-sumWeight φ₁ φ₂ x))) := by
    unfold seqNorm lpSum
    rw [iSup_subtype']
  rw [this, ← lpSum_equiv e, lpSum_prod hp]
  rfl

/-- The norm of `ℓ^p_φ(Γ₁ × Γ₂)`, `φ = φ₁(z) + φ₂(w)`, as an iterated norm, in the two orders. -/
theorem seqNorm_sumWeight (hp : p ≠ 0) (φ₁ φ₂ : Cn 1 → ℝ) (Γ₁ Γ₂ : Set ℂ) (F : Cn 2 → ℂ) :
    seqNorm (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂) F =
        lpSum p (fun γ : Γ₁ ↦ expWeight φ₁ γ * seqNorm φ₂ p (lineSet Γ₂) (sliceSnd F γ)) ∧
      seqNorm (sumWeight φ₁ φ₂) p (lineSeq Γ₁ fun _ ↦ Γ₂) F =
        lpSum p (fun l : Γ₂ ↦ expWeight φ₂ l * seqNorm φ₁ p (lineSet Γ₁) (sliceFst F l)) := by
  rw [seqNorm_lineSeq_const hp]
  constructor
  · refine congrArg _ (funext fun γ ↦ ?_)
    rw [seqNorm_lineSet, ← lpSum_const_mul hp (expWeight φ₁ γ)]
    exact congrArg _ (funext fun l ↦ (ofReal_norm_cnPair F γ l).2)
  · have hswap (f : Γ₁ → Γ₂ → ℝ≥0∞) : lpSum p (fun i ↦ lpSum p (f i)) =
        lpSum p (fun j ↦ lpSum p fun i ↦ f i j) := by
      rw [← lpSum_prod hp fun x ↦ f x.1 x.2, ← lpSum_prod hp fun x : Γ₂ × Γ₁ ↦ f x.2 x.1]
      exact lpSum_equiv (Equiv.prodComm Γ₁ Γ₂) fun x ↦ f x.2 x.1
    rw [hswap]
    refine congrArg _ (funext fun l ↦ ?_)
    rw [seqNorm_lineSet, ← lpSum_const_mul hp (expWeight φ₂ l)]
    exact congrArg _ (funext fun γ ↦ (ofReal_norm_cnPair F γ l).1)

/-- Summing over `Γ₁` and integrating over the second variable commute. -/
theorem lpInt_seqNorm_sliceFst (hp : p ≠ 0) (hΓ : Γ₁.Countable) (h₂ : Continuous φ₂)
    {F : Cn 2 → ℂ} (hF : Continuous F) :
    lpInt p (fun w ↦ expWeight φ₂ w * seqNorm φ₁ p (lineSet Γ₁) (sliceFst F w)) =
      lpSum p (fun γ : Γ₁ ↦ expWeight φ₁ γ * fockNorm φ₂ p (sliceSnd F γ)) := by
  have : Countable Γ₁ := hΓ.to_subtype
  have hc₂ (z : ℂ) : Continuous (sliceSnd F z) :=
    hF.comp (continuous_cnPair.comp (.prodMk continuous_const (by fun_prop)))
  have h1 (w : ℂ) : expWeight φ₂ w * seqNorm φ₁ p (lineSet Γ₁) (sliceFst F w) =
      lpSum p (fun γ : Γ₁ ↦ expWeight φ₁ γ * weightedAbs φ₂ (sliceSnd F γ) w) := by
    rw [seqNorm_lineSet, ← lpSum_const_mul hp (expWeight φ₂ w)]
    exact congrArg _ (funext fun γ ↦
      (ofReal_norm_cnPair F γ w).1.symm.trans (ofReal_norm_cnPair F γ w).2)
  simp_rw [h1]
  rw [lpInt_lpSum (f := fun (γ : Γ₁) w ↦ expWeight φ₁ γ * weightedAbs φ₂ (sliceSnd F γ) w) hp
    fun γ ↦ (measurable_weightedAbs h₂ (hc₂ γ)).const_mul _]
  refine congrArg _ (funext fun γ ↦ ?_)
  rw [lpInt_const_mul hp (c := expWeight φ₁ γ) ENNReal.ofReal_ne_top,
    fockNorm_eq_lpInt hp h₂ (hc₂ γ)]

/-- The product `f(z) g(w)` of entire functions is entire. -/
theorem differentiable_tensor {f g : Cn 1 → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) : Differentiable ℂ fun x : Cn 2 ↦ f (!₂[x 0]) * g (!₂[x 1]) := by
  have h (i : Fin 2) : Differentiable ℂ fun x : Cn 2 ↦ (!₂[x i] : Cn 1) := by
    refine differentiable_euclidean.2 fun j ↦ ?_
    rw [Subsingleton.elim j 0]
    exact differentiable_euclidean.1 (differentiable_id (𝕜 := ℂ) (E := Cn 2)) i
  exact (hf.comp (h 0)).mul (hg.comp (h 1))

/-! ## Slices -/

/-- In one variable, `BF^p_φ` is contained in `BF^∞_φ`, with a bound of the norm. -/
theorem exists_weightedAbs_le_fockNorm {m M : ℝ} (hφ : IsWeight m M φ) (hp : p ≠ 0) :
    ∃ C : ℝ≥0, ∀ f : Cn 1 → ℂ, Differentiable ℂ f → ∀ z,
      weightedAbs φ f z ≤ C * fockNorm φ p f := by
  obtain ⟨C, hC⟩ := exists_weighted_le_fockNorm hφ hp
  exact ⟨C, fun f hf z ↦ hC f hf _⟩

/-- Every slice `F(·, w)` is controlled by the norm of `F`. -/
theorem exists_fockNorm_sliceFst_le {m M : ℝ} (h₁ : Continuous φ₁) (h₂ : IsWeight m M φ₂)
    (hp : p ≠ 0) : ∃ C : ℝ≥0, ∀ F : Cn 2 → ℂ, Differentiable ℂ F → ∀ w,
      expWeight φ₂ w * fockNorm φ₁ p (sliceFst F w) ≤ C * fockNorm (sumWeight φ₁ φ₂) p F := by
  obtain ⟨C, hC⟩ := exists_weightedAbs_le_fockNorm h₂ hp
  refine ⟨C, fun F hF w ↦ ?_⟩
  rw [(fockNorm_sumWeight hp h₁ h₂.continuous hF.continuous).2,
    fockNorm_eq_lpInt hp h₁ (differentiable_sliceFst hF w).continuous,
    ← lpInt_const_mul hp (c := expWeight φ₂ w) ENNReal.ofReal_ne_top]
  refine lpInt_le_mul hp ENNReal.coe_ne_top fun z ↦ ?_
  rw [← (ofReal_norm_cnPair F z w).1, (ofReal_norm_cnPair F z w).2, mul_left_comm]
  exact mul_le_mul_right (hC _ (differentiable_sliceSnd hF z) w) _

/-- Every slice `F(z, ·)` is controlled by the norm of `F`. -/
theorem exists_fockNorm_sliceSnd_le {m M : ℝ} (h₁ : IsWeight m M φ₁) (h₂ : Continuous φ₂)
    (hp : p ≠ 0) : ∃ C : ℝ≥0, ∀ F : Cn 2 → ℂ, Differentiable ℂ F → ∀ z,
      expWeight φ₁ z * fockNorm φ₂ p (sliceSnd F z) ≤ C * fockNorm (sumWeight φ₁ φ₂) p F := by
  obtain ⟨C, hC⟩ := exists_weightedAbs_le_fockNorm h₁ hp
  refine ⟨C, fun F hF z ↦ ?_⟩
  rw [(fockNorm_sumWeight hp h₁.continuous h₂ hF.continuous).1,
    fockNorm_eq_lpInt hp h₂ (differentiable_sliceSnd hF z).continuous,
    ← lpInt_const_mul hp (c := expWeight φ₁ z) ENNReal.ofReal_ne_top]
  refine lpInt_le_mul hp ENNReal.coe_ne_top fun w ↦ ?_
  rw [← (ofReal_norm_cnPair F z w).2, (ofReal_norm_cnPair F z w).1, mul_left_comm]
  exact mul_le_mul_right (hC _ (differentiable_sliceFst hF w) z) _

/-- A slice `F(·, w)` of an element of `BF^p_φ(ℂ²)` is in `BF^p_{φ₁}`. -/
theorem MemFock.sliceFst {m M : ℝ} (h₁ : Continuous φ₁) (h₂ : IsWeight m M φ₂) (hp : p ≠ 0)
    {F : Cn 2 → ℂ} (hF : MemFock (sumWeight φ₁ φ₂) p F) (w : ℂ) :
    MemFock φ₁ p (FH.sliceFst F w) := by
  obtain ⟨C, hC⟩ := exists_fockNorm_sliceFst_le h₁ h₂ hp
  refine ⟨differentiable_sliceFst hF.1 w, lt_top_iff_ne_top.2 fun h ↦ ?_⟩
  have := hC F hF.1 w
  rw [h, ENNReal.mul_top (by simp [expWeight, Real.exp_pos])] at this
  exact (ENNReal.mul_lt_top ENNReal.coe_lt_top hF.2).not_ge this

/-- A slice `F(z, ·)` of an element of `BF^p_φ(ℂ²)` is in `BF^p_{φ₂}`. -/
theorem MemFock.sliceSnd {m M : ℝ} (h₁ : IsWeight m M φ₁) (h₂ : Continuous φ₂) (hp : p ≠ 0)
    {F : Cn 2 → ℂ} (hF : MemFock (sumWeight φ₁ φ₂) p F) (z : ℂ) :
    MemFock φ₂ p (FH.sliceSnd F z) := by
  obtain ⟨C, hC⟩ := exists_fockNorm_sliceSnd_le h₁ h₂ hp
  refine ⟨differentiable_sliceSnd hF.1 z, lt_top_iff_ne_top.2 fun h ↦ ?_⟩
  have := hC F hF.1 z
  rw [h, ENNReal.mul_top (by simp [expWeight, Real.exp_pos])] at this
  exact (ENNReal.mul_lt_top ENNReal.coe_lt_top hF.2).not_ge this

end FH
