/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Lines
public import FockHypersurfaces.Omitted.GraphArea

/-!
# The Lelong–Poincaré formula with the area of the hypersurface

See `blueprint/M21_Omitted.md`, part N.

## Implementation notes

* Both sides of the formula are quadratic forms in the vector `v`, so it is enough to prove it for
  `v` transversal to `W` at the point considered. In unitary coordinates `(x, y)` with `y` along `v`
  (not along the normal) `W` is a graph `y = g x`, and the formula follows from Fubini's theorem,
  the formula in one variable and the area formula for graphs.
* No uniform flatness of `W` is assumed.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace

public section

namespace FH

variable {n : ℕ} {T : Cn (n + 1) → ℂ}

/-- The formula in one variable, for a holomorphic function with a single, simple zero in a disc,
tested against a function supported in the disc. -/
private theorem integral_log_norm_mul_levi_disc {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a : ℂ}
    {b : ℝ} (ha : f a = 0) (ha' : deriv f a ≠ 0) (huniq : ∀ y, ‖y‖ < b → f y = 0 → y = a)
    {ψ : Cn 1 → ℝ} (hψ : IsTest (ball 0 b) ψ) (c : Cn 1) :
    ∫ s, Real.log ‖f (s 0)‖ * levi ψ s c = Real.pi / 2 * ‖c‖ ^ 2 * ψ !₂[a] := by
  set h : ℂ → ℂ := dslope f a with hh
  have hhd : Differentiable ℂ h := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope univ_mem).2 hf.differentiableOn)
  have hfac : ∀ y, f y = (y - a) * h y := fun y ↦ by
    have := sub_smul_dslope f a y
    rw [ha, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hn : ∀ s : Cn 1, ‖s‖ = ‖s 0‖ := fun s ↦ by
    simp [EuclideanSpace.norm_eq]
  have hh0 : ∀ s ∈ ball (0 : Cn 1) b, h (s 0) ≠ 0 := fun s hs h0 ↦ by
    have hsb : ‖s 0‖ < b := by rwa [← hn, ← mem_ball_zero_iff]
    have hsa : s 0 = a := huniq _ hsb (by rw [hfac, h0, mul_zero])
    rw [hsa, hh, dslope_same] at h0
    exact ha' h0
  have hp : Differentiable ℂ fun s : Cn 1 ↦ s 0 :=
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).differentiable
  have h1 : Differentiable ℂ fun s : Cn 1 ↦ s 0 - a := hp.sub_const a
  have h2 : Differentiable ℂ fun s : Cn 1 ↦ h (s 0) := hhd.comp hp
  have hne1 : ∃ s : Cn 1, s 0 - a ≠ 0 := ⟨!₂[a + 1], by simp⟩
  have hne2 : ∃ s : Cn 1, h (s 0) ≠ 0 := ⟨!₂[a], by simpa [hh] using ha'⟩
  have hψ2 : ContDiff ℝ 2 ψ := hψ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hint : ∀ {F : Cn 1 → ℂ}, Differentiable ℂ F → (∃ s, F s ≠ 0) →
      Integrable fun s ↦ Real.log ‖F s‖ * levi ψ s c := fun hF h0 ↦
    (locallyIntegrable_log_norm hF h0).integrable_smul_right_of_hasCompactSupport
      (continuous_levi hψ2 c) (hasCompactSupport_levi_apply hψ.hasCompactSupport c)
  have hae : ∀ᵐ s : Cn 1, s 0 - a ≠ 0 := by
    rw [ae_iff]
    simpa [zeroSet] using volume_zeroSet h1 hne1
  have hsum : (fun s : Cn 1 ↦ Real.log ‖f (s 0)‖ * levi ψ s c) =ᵐ[volume] fun s ↦
      Real.log ‖s 0 - a‖ * levi ψ s c + Real.log ‖h (s 0)‖ * levi ψ s c := by
    filter_upwards [hae] with s hs
    by_cases hsψ : s ∈ tsupport ψ
    · rw [hfac, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hs)
        (norm_ne_zero_iff.2 (hh0 s (hψ.tsupport_subset hsψ))), add_mul]
    · simp [levi_eq_zero_of_notMem_tsupport hsψ]
  rw [integral_congr_ae hsum, integral_add (hint h1 hne1) (hint h2 hne2)]
  have hz := integral_log_norm_mul_levi_eq_zero isOpen_ball h2.differentiableOn hh0 hψ c
  have hΓ : IsSeparated 1 {a} := ⟨one_pos, fun x hx y hy h ↦ (h (hx.trans hy.symm)).elim⟩
  have ho := integral_log_norm_mul_levi_one hΓ (σ := fun z ↦ z - a)
    (differentiable_id.sub_const a) (fun z ↦ sub_eq_zero) (fun z _ ↦ by simp)
    (χ := ψ) ⟨hψ.contDiff, hψ.hasCompactSupport, subset_univ _⟩ c
  rw [ho, hz, add_zero, tsum_singleton a fun z ↦ ψ !₂[z]]

/-- A product neighbourhood of a point `w₀` of `W` in unitary coordinates, in which `W` is the
graph `y = g x`. -/
private structure Box (T : Cn (n + 1) → ℂ) (w₀ : Cn (n + 1))
    (A : WithLp 2 (Cn n × ℂ) ≃ₗᵢ[ℂ] Cn (n + 1)) where
  a : ℝ
  b : ℝ
  c₀ : ℝ
  g : Cn n → ℂ
  a_pos : 0 < a
  b_pos : 0 < b
  c₀_pos : 0 < c₀
  diff : ∀ x ∈ ball (0 : Cn n) a, DifferentiableAt ℂ g x
  lt : ∀ x ∈ ball (0 : Cn n) a, ‖g x‖ < b
  zero : ∀ x ∈ ball (0 : Cn n) a, T (w₀ + A (WithLp.toLp 2 (x, g x))) = 0
  uniq : ∀ x ∈ ball (0 : Cn n) a, ∀ y, ‖y‖ < b → T (w₀ + A (WithLp.toLp 2 (x, y))) = 0 → y = g x
  le : ∀ x ∈ ball (0 : Cn n) a, c₀ * ‖fderiv ℂ T (w₀ + A (WithLp.toLp 2 (x, g x)))‖ ≤
    ‖fderiv ℂ T (w₀ + A (WithLp.toLp 2 (x, g x))) (A (WithLp.toLp 2 (0, 1)))‖

private theorem nonempty_box (hT : IsDefining T) {w₀ : Cn (n + 1)} (hw : T w₀ = 0)
    {A : WithLp 2 (Cn n × ℂ) ≃ₗᵢ[ℂ] Cn (n + 1)}
    (hA : fderiv ℂ T w₀ (A (WithLp.toLp 2 (0, 1))) ≠ 0) : Nonempty (Box T w₀ A) := by
  set t : Cn n × ℂ → ℂ := fun p ↦ T (w₀ + A (WithLp.toLp 2 p))
  set L : Cn n × ℂ → (Cn (n + 1) →L[ℂ] ℂ) := fun p ↦ fderiv ℂ T (w₀ + A (WithLp.toLp 2 p))
  have hL0 : L (0, 0) = fderiv ℂ T w₀ := by simp only [L, add_coords_zero]
  have htd : Differentiable ℂ t := fun p ↦
    (hasFDerivAt_comp_coords hT.differentiable A w₀ p).differentiableAt
  obtain ⟨g, hg0, hg, huniq⟩ := exists_implicit htd (x₀ := 0) (y₀ := 0)
    (by simp only [t, add_coords_zero, hw])
    (by
      rw [show fderiv ℂ t (0, 0) (0, 1) = L (0, 0) (A (WithLp.toLp 2 (0, 1))) from
        fderiv_comp_coords_apply hT.differentiable A w₀ _ _, hL0]
      exact hA)
  have hLc : Continuous L :=
    ((hT.differentiable.contDiff_of_finiteDimensional (n := 1)).continuous_fderiv
      one_ne_zero).comp (by fun_prop)
  set e := A (WithLp.toLp 2 (0, 1))
  set c₀ : ℝ := ‖fderiv ℂ T w₀ e‖ / 2 / (‖fderiv ℂ T w₀‖ + 1) with hc₀
  have he0 : 0 < ‖fderiv ℂ T w₀ e‖ := norm_pos_iff.2 hA
  have h1 : ∀ᶠ p in 𝓝 ((0, 0) : Cn n × ℂ), ‖fderiv ℂ T w₀ e‖ / 2 < ‖L p e‖ ∧
      ‖L p‖ < ‖fderiv ℂ T w₀‖ + 1 := by
    refine ((hLc.clm_apply continuous_const).norm.continuousAt.eventually_const_lt ?_).and
      (hLc.norm.continuousAt.eventually_lt_const ?_)
    · change _ < ‖L (0, 0) e‖
      rw [hL0]; linarith
    · change ‖L (0, 0)‖ < _
      rw [hL0]; linarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and huniq)
  have hgc : ContinuousAt g 0 := hg.self_of_nhds.1.continuousAt
  have h2 : ∀ᶠ x in 𝓝 (0 : Cn n), ‖g x‖ < r ∧ x ∈ ball 0 r :=
    (hgc.norm.eventually_lt_const (by simpa [hg0] using hr)).and (ball_mem_nhds 0 hr)
  obtain ⟨a, ha, hab⟩ := Metric.eventually_nhds_iff_ball.1 (hg.and h2)
  have hmem : ∀ x ∈ ball (0 : Cn n) a, ∀ y : ℂ, ‖y‖ < r → (x, y) ∈ ball ((0, 0) : Cn n × ℂ) r :=
    fun x hx y hy ↦ by
      rw [← ball_prod_same]
      exact ⟨(hab x hx).2.2, mem_ball_zero_iff.2 hy⟩
  refine ⟨⟨a, r, c₀, g, ha, hr, by positivity, fun x hx ↦ (hab x hx).1.1,
    fun x hx ↦ (hab x hx).2.1, fun x hx ↦ (hab x hx).1.2,
    fun x hx y hy h ↦ (hball _ (hmem x hx y hy)).2 h, fun x hx ↦ ?_⟩⟩
  obtain ⟨h3, h4⟩ := (hball _ (hmem x hx _ (hab x hx).2.1)).1
  refine (mul_le_mul_of_nonneg_left h4.le (by positivity)).trans ?_
  rw [hc₀, div_mul_cancel₀ _ (by positivity)]
  exact h3.le

namespace Box

variable {w₀ : Cn (n + 1)} {A : WithLp 2 (Cn n × ℂ) ≃ₗᵢ[ℂ] Cn (n + 1)}

/-- The neighbourhood of `w₀`. -/
private def nhd (B : Box T w₀ A) : Set (Cn (n + 1)) :=
  {z | (A.symm (z - w₀)).fst ∈ ball 0 B.a ∧ (A.symm (z - w₀)).snd ∈ ball 0 B.b}

/-- The parametrization of `W` near `w₀`. -/
private def graph (B : Box T w₀ A) (x : Cn n) : Cn (n + 1) :=
  w₀ + A (WithLp.toLp 2 (x, B.g x))

private theorem isOpen_nhd (B : Box T w₀ A) : IsOpen B.nhd := by
  have h1 : Continuous fun z : Cn (n + 1) ↦ (A.symm (z - w₀)).fst := by fun_prop
  have h2 : Continuous fun z : Cn (n + 1) ↦ (A.symm (z - w₀)).snd := by fun_prop
  exact (isOpen_ball.preimage h1).inter (isOpen_ball.preimage h2)

private theorem mem_nhd_iff (B : Box T w₀ A) (x : Cn n) (y : ℂ) :
    w₀ + A (WithLp.toLp 2 (x, y)) ∈ B.nhd ↔ x ∈ ball 0 B.a ∧ y ∈ ball 0 B.b := by
  simp only [nhd, mem_ofPred_eq, add_sub_cancel_left, A.symm_apply_apply, WithLp.toLp_fst,
    WithLp.toLp_snd]

private theorem self_mem_nhd (B : Box T w₀ A) : w₀ ∈ B.nhd := by
  have := (B.mem_nhd_iff 0 0).2 ⟨mem_ball_self B.a_pos, mem_ball_self B.b_pos⟩
  rwa [add_coords_zero] at this

private theorem zeroSet_inter_nhd (B : Box T w₀ A) : zeroSet T ∩ B.nhd = B.graph '' ball 0 B.a := by
  ext z
  constructor
  · rintro ⟨hz, hzV⟩
    obtain ⟨⟨x, y⟩, rfl⟩ : ∃ p : Cn n × ℂ, w₀ + A (WithLp.toLp 2 p) = z :=
      ⟨(A.symm (z - w₀)).ofLp, by simp⟩
    obtain ⟨hx, hy⟩ := (B.mem_nhd_iff x y).1 hzV
    exact ⟨x, hx, by rw [graph, B.uniq x hx y (mem_ball_zero_iff.1 hy) hz]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨B.zero x hx, (B.mem_nhd_iff x _).2 ⟨hx, mem_ball_zero_iff.2 (B.lt x hx)⟩⟩

private theorem apply_ne_zero (B : Box T w₀ A) (hT : IsDefining T) {x : Cn n}
    (hx : x ∈ ball (0 : Cn n) B.a) :
    fderiv ℂ T (B.graph x) (A (WithLp.toLp 2 (0, 1))) ≠ 0 := fun h ↦ by
  have h1 := B.le x hx
  rw [← graph, h, norm_zero] at h1
  exact hT.fderiv_ne_zero _ (B.zero x hx)
    (norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h1 B.c₀_pos) (norm_nonneg _)))

/-- On the graph, `|⟨u, ν⟩|² (1 + |∂g|²) = |u|²` for `u` along the `y` axis. -/
private theorem ratio_mul (B : Box T w₀ A) (hT : IsDefining T) {x : Cn n}
    (hx : x ∈ ball (0 : Cn n) B.a) (k : ℂ) :
    (1 + ‖fderiv ℂ B.g x‖ ^ 2) * (‖fderiv ℂ T (B.graph x) (A (WithLp.toLp 2 (0, k)))‖ /
      ‖fderiv ℂ T (B.graph x)‖) ^ 2 = ‖k‖ ^ 2 := by
  have he := B.apply_ne_zero hT hx
  set L := fderiv ℂ T (B.graph x)
  have htan : ∀ x', L (A (WithLp.toLp 2 (x', fderiv ℂ B.g x x'))) = 0 := fun x' ↦ by
    have h1 := (hasFDerivAt_comp_coords hT.differentiable A w₀ (x, B.g x)).comp x
      (f := fun x ↦ (x, B.g x)) ((hasFDerivAt_id x).prodMk (B.diff x hx).hasFDerivAt)
    have h2 : HasFDerivAt (fun x ↦ T (w₀ + A (WithLp.toLp 2 (x, B.g x))))
        (0 : Cn n →L[ℂ] ℂ) x := by
      refine (hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hx] with x' hx' using B.zero x' hx'
    exact DFunLike.congr_fun (h1.unique h2) x'
  have hsq := norm_sq_of_graph A _ L htan
  have hk : L (A (WithLp.toLp 2 (0, k))) = k * L (A (WithLp.toLp 2 (0, 1))) := by
    rw [← smul_eq_mul, ← map_smul, ← map_smul, ← WithLp.toLp_smul]
    simp
  have : ‖L‖ ≠ 0 := fun h ↦ he (by rw [norm_eq_zero.1 h]; rfl)
  rw [hk, norm_mul, div_pow, mul_pow, hsq]
  have : ‖L (A (WithLp.toLp 2 (0, 1)))‖ ≠ 0 := norm_ne_zero_iff.2 he
  have : (0 : ℝ) < 1 + ‖fderiv ℂ B.g x‖ ^ 2 := by positivity
  field_simp

private theorem one_add_le (B : Box T w₀ A) (hT : IsDefining T) {x : Cn n}
    (hx : x ∈ ball (0 : Cn n) B.a) : 1 + ‖fderiv ℂ B.g x‖ ^ 2 ≤ (B.c₀ ^ 2)⁻¹ := by
  have h := B.ratio_mul hT hx 1
  rw [norm_one, one_pow] at h
  have hL : 0 < ‖fderiv ℂ T (B.graph x)‖ :=
    norm_pos_iff.2 (hT.fderiv_ne_zero _ (B.zero x hx))
  have h2 : B.c₀ ≤ ‖fderiv ℂ T (B.graph x) (A (WithLp.toLp 2 (0, 1)))‖ /
      ‖fderiv ℂ T (B.graph x)‖ := (le_div_iff₀ hL).2 (B.le x hx)
  have hc := B.c₀_pos
  rw [← one_div, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le h2 2) (by positivity)).trans_eq h

private theorem surfaceArea_nhd_lt_top (B : Box T w₀ A) (hT : IsDefining T) :
    surfaceArea T B.nhd < ⊤ := by
  rw [surfaceArea, Measure.restrict_apply B.isOpen_nhd.measurableSet, inter_comm,
    B.zeroSet_inter_nhd]
  change μHE[2 * n] ((fun x ↦ w₀ + A (WithLp.toLp 2 (x, B.g x))) '' ball 0 B.a) < ⊤
  rw [area_graph A w₀ measurableSet_ball B.diff]
  refine (setLIntegral_mono measurable_const fun x hx ↦
    ENNReal.ofReal_le_ofReal (B.one_add_le hT hx)).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

private theorem integral_surfaceArea (B : Box T w₀ A) {f : Cn (n + 1) → ℝ}
    (hf : ∀ z ∉ B.nhd, f z = 0) :
    ∫ z, f z ∂surfaceArea T = ∫ x in ball 0 B.a, (1 + ‖fderiv ℂ B.g x‖ ^ 2) * f (B.graph x) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf, surfaceArea,
    Measure.restrict_restrict B.isOpen_nhd.measurableSet, inter_comm, B.zeroSet_inter_nhd]
  exact setIntegral_graph A w₀ measurableSet_ball B.diff f

/-- The restriction of a test function to a slice is a test function on the disc. -/
private theorem isTest_slice (B : Box T w₀ A) {χ : Cn (n + 1) → ℝ} (hχ : IsTest B.nhd χ)
    (x : Cn n) (hc : ContDiff ℝ (⊤ : ℕ∞) fun s : Cn 1 ↦ w₀ + A (WithLp.toLp 2 (x, s 0))) :
    IsTest (ball 0 B.b) fun s : Cn 1 ↦ χ (w₀ + A (WithLp.toLp 2 (x, s 0))) := by
  set K : Set (Cn 1) := (fun z ↦ !₂[(A.symm (z - w₀)).snd]) '' tsupport χ
  have hKc : IsCompact K := hχ.hasCompactSupport.isCompact.image
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ by fun_prop))
  have hsub : Function.support (fun s : Cn 1 ↦ χ (w₀ + A (WithLp.toLp 2 (x, s 0)))) ⊆ K :=
    fun s hs ↦ by
      refine ⟨_, subset_tsupport χ hs, ?_⟩
      ext i
      simp [Subsingleton.elim i 0]
  refine ⟨hχ.contDiff.comp hc, .of_support_subset_isCompact hKc hsub,
    (closure_minimal hsub hKc.isClosed).trans ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have := (hχ.tsupport_subset hz).2
  rw [mem_ball_zero_iff] at this ⊢
  simpa [EuclideanSpace.norm_eq] using this

/-- The integral in `y` over a slice through the neighbourhood. -/
private theorem integral_slice (B : Box T w₀ A) (hT : IsDefining T) {χ : Cn (n + 1) → ℝ}
    (hχ : IsTest B.nhd χ) {x : Cn n} (hx : x ∈ ball (0 : Cn n) B.a) (c : ℂ) :
    ∫ y : ℂ, Real.log ‖T (w₀ + A (WithLp.toLp 2 (x, y)))‖ *
        levi χ (w₀ + A (WithLp.toLp 2 (x, y))) (A (WithLp.toLp 2 (0, c))) =
      Real.pi / 2 * ‖c‖ ^ 2 * χ (B.graph x) := by
  set ℓ : Cn 1 →L[ℂ] Cn (n + 1) := (coordsCLM A).comp
    ((ContinuousLinearMap.inr ℂ (Cn n) ℂ).comp (EuclideanSpace.proj (0 : Fin 1)))
  set h : Cn 1 → Cn (n + 1) := fun s ↦ w₀ + A (WithLp.toLp 2 (x, s 0)) with hh
  have hha : h = fun s ↦ (w₀ + coordsCLM A (x, 0)) + ℓ s := by
    ext1 s
    have : (x, s 0) = (x, (0 : ℂ)) + (0, s 0) := by simp
    simp only [hh, ← coordsCLM_apply]
    rw [this, map_add, add_assoc]
    rfl
  have hhd (s : Cn 1) : HasFDerivAt (𝕜 := ℂ) h ℓ s := hha ▸ ℓ.hasFDerivAt.const_add _
  have hhc : ContDiff ℝ (⊤ : ℕ∞) h := by
    rw [hha]
    exact contDiff_const.add (ℓ.restrictScalars ℝ).contDiff
  have hψ : IsTest (ball 0 B.b) fun s ↦ χ (h s) := B.isTest_slice hχ x hhc
  have hf : Differentiable ℂ fun y ↦ T (w₀ + A (WithLp.toLp 2 (x, y))) := fun y ↦
    ((hasFDerivAt_comp_coords hT.differentiable A w₀ (x, y)).comp y (f := fun y ↦ (x, y))
      ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))).differentiableAt
  have hf' : deriv (fun y ↦ T (w₀ + A (WithLp.toLp 2 (x, y)))) (B.g x) =
      fderiv ℂ T (B.graph x) (A (WithLp.toLp 2 (0, 1))) :=
    (((hasFDerivAt_comp_coords hT.differentiable A w₀ (x, B.g x)).comp (B.g x)
      (f := fun y ↦ (x, y)) ((hasFDerivAt_const x _).prodMk (hasFDerivAt_id _))).hasDerivAt).deriv
  have h1 := integral_log_norm_mul_levi_disc hf (B.zero x hx) (hf' ▸ B.apply_ne_zero hT hx)
    (fun y hy h0 ↦ B.uniq x hx y hy h0) hψ !₂[c]
  have hlevi (s : Cn 1) : levi (fun s ↦ χ (h s)) s (!₂[c]) =
      levi χ (h s) (A (WithLp.toLp 2 (0, c))) := by
    have han : AnalyticAt ℂ h s := hha ▸ analyticAt_const.add (ℓ.analyticAt s)
    rw [levi_comp_analyticAt (hχ.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) han,
      (hhd s).fderiv]
    rfl
  set e := (OrthonormalBasis.singleton (Fin 1) ℂ).repr
  have he (s : Cn 1) : e.symm s = s 0 := by
    rw [e.symm_apply_eq]
    ext i
    simp [e, Subsingleton.elim i 0]
  let e' : Cn 1 ≃ₗᵢ[ℝ] ℂ :=
    { e.symm.toLinearEquiv.restrictScalars ℝ with norm_map' := e.symm.norm_map }
  rw [← e'.measurePreserving.integral_comp e'.toHomeomorph.measurableEmbedding]
  have he' (s : Cn 1) : e' s = s 0 := he s
  have hn : ‖(!₂[c] : Cn 1)‖ = ‖c‖ := by simp [EuclideanSpace.norm_eq]
  have hg : h (!₂[B.g x]) = B.graph x := rfl
  rw [hn, hg] at h1
  rw [← h1]
  exact integral_congr_ae (.of_forall fun s ↦ by simp only [he', hlevi]; rfl)

private theorem integral_log_mul_levi (B : Box T w₀ A) (hT : IsDefining T)
    {χ : Cn (n + 1) → ℝ} (hχ : IsTest B.nhd χ) (c : ℂ) :
    ∫ z, Real.log ‖T z‖ * levi χ z (A (WithLp.toLp 2 (0, c))) =
      Real.pi / 2 * ‖c‖ ^ 2 * ∫ x in ball 0 B.a, χ (B.graph x) := by
  have hmp := measurePreserving_coords A w₀
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hint : Integrable fun z ↦ Real.log ‖T z‖ * levi χ z (A (WithLp.toLp 2 (0, c))) :=
    (locallyIntegrable_log_norm hT.differentiable
      hT.exists_ne_zero).integrable_smul_right_of_hasCompactSupport
      (continuous_levi hχ2 _) (hasCompactSupport_levi_apply hχ.hasCompactSupport _)
  have hint2 := hmp.integrable_comp_of_integrable hint
  rw [← hmp.integral_comp (measurableEmbedding_coords A w₀), Measure.volume_eq_prod,
    integral_prod _ (by rwa [← Measure.volume_eq_prod]), ← integral_const_mul,
    ← integral_indicator measurableSet_ball]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ ball (0 : Cn n) B.a
  · simp only [indicator_of_mem hx, B.integral_slice hT hχ hx c]
  · simp only [indicator_of_notMem hx]
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    have : w₀ + A (WithLp.toLp 2 (x, y)) ∉ tsupport χ := fun h ↦
      hx ((B.mem_nhd_iff x y).1 (hχ.tsupport_subset h)).1
    simp [levi_eq_zero_of_notMem_tsupport this]

/-- The formula in the neighbourhood of `w₀`, for a vector along the `y` axis. -/
private theorem formula (B : Box T w₀ A) (hT : IsDefining T) {χ : Cn (n + 1) → ℝ}
    (hχ : IsTest B.nhd χ) (c : ℂ) :
    ∫ z, Real.log ‖T z‖ * levi χ z (A (WithLp.toLp 2 (0, c))) =
      Real.pi / 2 * ∫ ζ, χ ζ * (‖fderiv ℂ T ζ (A (WithLp.toLp 2 (0, c)))‖ /
        ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T := by
  rw [B.integral_log_mul_levi hT hχ c, B.integral_surfaceArea fun z hz ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hχ.tsupport_subset h), zero_mul],
    mul_assoc, ← integral_const_mul (‖c‖ ^ 2)]
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
  simp only [← B.ratio_mul hT hx c]
  ring

end Box

/-- A neighbourhood of `w₀ ∈ W` in which the formula holds for a vector `u` transversal to `W`
at `w₀`. -/
private theorem exists_nhd_transversal (hT : IsDefining T) {w₀ u : Cn (n + 1)} (hw : T w₀ = 0)
    (hu : fderiv ℂ T w₀ u ≠ 0) :
    ∃ V : Set (Cn (n + 1)), IsOpen V ∧ w₀ ∈ V ∧ surfaceArea T V < ⊤ ∧
      ∀ χ : Cn (n + 1) → ℝ, IsTest V χ → ∫ z, Real.log ‖T z‖ * levi χ z u =
        Real.pi / 2 * ∫ ζ, χ ζ * (‖fderiv ℂ T ζ u‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T := by
  have hu0 : u ≠ 0 := fun h ↦ hu (by rw [h, map_zero])
  have hL : innerSL ℂ u ≠ 0 := fun h ↦
    hu0 (by rw [← norm_eq_zero, ← innerSL_apply_norm (𝕜 := ℂ), h, norm_zero])
  obtain ⟨A, hA, -, hA1⟩ := exists_adapted hL
  have hker : (innerSL ℂ u).toLinearMap.kerᗮ = ℂ ∙ u := by
    rw [show (innerSL ℂ u).toLinearMap.ker = (ℂ ∙ u)ᗮ from ?_, Submodule.orthogonal_orthogonal]
    ext z
    simp [Submodule.mem_orthogonal_singleton_iff_inner_right]
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 (hker ▸ hA 1)
  have hk0 : k ≠ 0 := fun h ↦ hA1 (by rw [← hk, h, zero_smul, map_zero])
  have hue : A (WithLp.toLp 2 (0, k⁻¹)) = u := by
    have : WithLp.toLp 2 ((0 : Cn n), k⁻¹) = k⁻¹ • WithLp.toLp 2 ((0 : Cn n), (1 : ℂ)) := by
      rw [← WithLp.toLp_smul]
      simp
    rw [this, map_smul, ← hk, inv_smul_smul₀ hk0]
  obtain ⟨B⟩ := nonempty_box hT hw (A := A) (by
    rw [← hk, map_smul]
    exact smul_ne_zero hk0 hu)
  refine ⟨B.nhd, B.isOpen_nhd, B.self_mem_nhd, B.surfaceArea_nhd_lt_top hT, fun χ hχ ↦ ?_⟩
  rw [← hue]
  exact B.formula hT hχ _

/-- The area of a smooth hypersurface is locally finite. -/
theorem isLocallyFiniteMeasure_surfaceArea (hT : IsDefining T) :
    IsLocallyFiniteMeasure (surfaceArea T) := by
  refine ⟨fun z ↦ ?_⟩
  by_cases hz : T z = 0
  · obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 (hT.fderiv_ne_zero z hz)
    obtain ⟨V, hV, hzV, hfin, -⟩ := exists_nhd_transversal hT hz hu
    exact ⟨V, hV.mem_nhds hzV, hfin⟩
  · refine ⟨(zeroSet T)ᶜ, hT.isClosed_zeroSet.isOpen_compl.mem_nhds hz, ?_⟩
    rw [surfaceArea, Measure.restrict_apply hT.isClosed_zeroSet.isOpen_compl.measurableSet,
      compl_inter_self, measure_empty]
    exact ENNReal.zero_lt_top

private theorem integrable_surfaceArea (hT : IsDefining T) {χ : Cn (n + 1) → ℝ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (v : Cn (n + 1)) :
    Integrable (fun ζ ↦ χ ζ * (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2) (surfaceArea T) := by
  have := isLocallyFiniteMeasure_surfaceArea hT
  have hd : Continuous (fderiv ℂ T) :=
    (hT.differentiable.contDiff_of_finiteDimensional (n := 1)).continuous_fderiv one_ne_zero
  refine (hχ.integrable_of_hasCompactSupport hc).mul_bdd (c := ‖v‖ ^ 2) ?_
    (.of_forall fun ζ ↦ ?_)
  · exact (((hd.clm_apply continuous_const).norm.measurable.div hd.norm.measurable).pow_const
      2).aestronglyMeasurable
  · rw [norm_pow, Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _)
        (by rw [mul_comm]; exact (fderiv ℂ T ζ).le_opNorm v)) 2

private theorem levi_parallelogram (χ : Cn (n + 1) → ℝ) (z ν v : Cn (n + 1)) :
    levi χ z (ν + v) + levi χ z (ν - v) = 2 * levi χ z ν + 2 * levi χ z v := by
  simp only [levi, smul_add, smul_sub, map_add, map_sub, add_apply, sub_apply]
  ring

private theorem ratio_parallelogram (L : Cn (n + 1) →L[ℂ] ℂ) (ν v : Cn (n + 1)) :
    (‖L (ν + v)‖ / ‖L‖) ^ 2 + (‖L (ν - v)‖ / ‖L‖) ^ 2 =
      2 * (‖L ν‖ / ‖L‖) ^ 2 + 2 * (‖L v‖ / ‖L‖) ^ 2 := by
  have h := parallelogram_law_with_norm ℂ (L ν) (L v)
  rw [← map_add, ← map_sub] at h
  simp only [div_pow]
  rw [← add_div, h]
  ring

/-- Both sides of the formula are quadratic forms in `v`. -/
private theorem formula_of_parallelogram (hT : IsDefining T) {χ : Cn (n + 1) → ℝ}
    (hχ : IsTest univ χ) (ν v : Cn (n + 1))
    (e₀ : ∫ z, Real.log ‖T z‖ * levi χ z ν = Real.pi / 2 *
      ∫ ζ, χ ζ * (‖fderiv ℂ T ζ ν‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T)
    (e₁ : ∫ z, Real.log ‖T z‖ * levi χ z (ν + v) = Real.pi / 2 *
      ∫ ζ, χ ζ * (‖fderiv ℂ T ζ (ν + v)‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T)
    (e₂ : ∫ z, Real.log ‖T z‖ * levi χ z (ν - v) = Real.pi / 2 *
      ∫ ζ, χ ζ * (‖fderiv ℂ T ζ (ν - v)‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T) :
    ∫ z, Real.log ‖T z‖ * levi χ z v = Real.pi / 2 *
      ∫ ζ, χ ζ * (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hl (u : Cn (n + 1)) : Integrable fun z ↦ Real.log ‖T z‖ * levi χ z u :=
    (locallyIntegrable_log_norm hT.differentiable
      hT.exists_ne_zero).integrable_smul_right_of_hasCompactSupport
      (continuous_levi hχ2 _) (hasCompactSupport_levi_apply hχ.hasCompactSupport _)
  have hr := integrable_surfaceArea hT hχ.contDiff.continuous hχ.hasCompactSupport
  have hL : (∫ z, Real.log ‖T z‖ * levi χ z (ν + v)) + ∫ z, Real.log ‖T z‖ * levi χ z (ν - v) =
      2 * (∫ z, Real.log ‖T z‖ * levi χ z ν) + 2 * ∫ z, Real.log ‖T z‖ * levi χ z v := by
    rw [← integral_add (hl _) (hl _), ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hl _).const_mul _) ((hl _).const_mul _)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [← mul_add, levi_parallelogram]
    ring
  have hR : (∫ ζ, χ ζ * (‖fderiv ℂ T ζ (ν + v)‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T) +
      ∫ ζ, χ ζ * (‖fderiv ℂ T ζ (ν - v)‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T =
      2 * (∫ ζ, χ ζ * (‖fderiv ℂ T ζ ν‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T) +
      2 * ∫ ζ, χ ζ * (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T := by
    rw [← integral_add (hr _) (hr _), ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hr _).const_mul _) ((hr _).const_mul _)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [← mul_add, ratio_parallelogram]
    ring
  rw [e₀, e₁, e₂, ← mul_add, hR] at hL
  linarith

/-- A neighbourhood of any point of `W` in which the formula holds. -/
private theorem exists_nhd_of_eq_zero (hT : IsDefining T) {w₀ : Cn (n + 1)} (hw : T w₀ = 0)
    (v : Cn (n + 1)) :
    ∃ V : Set (Cn (n + 1)), IsOpen V ∧ w₀ ∈ V ∧
      ∀ χ : Cn (n + 1) → ℝ, IsTest V χ → ∫ z, Real.log ‖T z‖ * levi χ z v =
        Real.pi / 2 * ∫ ζ, χ ζ * (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T := by
  by_cases hv : fderiv ℂ T w₀ v ≠ 0
  · obtain ⟨V, hV, hwV, -, h⟩ := exists_nhd_transversal hT hw hv
    exact ⟨V, hV, hwV, h⟩
  rw [not_not] at hv
  obtain ⟨ν, hν⟩ := DFunLike.ne_iff.1 (hT.fderiv_ne_zero w₀ hw)
  rw [zero_apply] at hν
  obtain ⟨V₀, hV₀, hw₀, -, h₀⟩ := exists_nhd_transversal hT hw hν
  obtain ⟨V₁, hV₁, hw₁, -, h₁⟩ := exists_nhd_transversal hT hw (u := ν + v)
    (by rwa [map_add, hv, add_zero])
  obtain ⟨V₂, hV₂, hw₂, -, h₂⟩ := exists_nhd_transversal hT hw (u := ν - v)
    (by rwa [map_sub, hv, sub_zero])
  refine ⟨V₀ ∩ V₁ ∩ V₂, (hV₀.inter hV₁).inter hV₂, ⟨⟨hw₀, hw₁⟩, hw₂⟩, fun χ hχ ↦ ?_⟩
  have hχV : ∀ W, V₀ ∩ V₁ ∩ V₂ ⊆ W → IsTest W χ := fun W hW ↦
    ⟨hχ.contDiff, hχ.hasCompactSupport, hχ.tsupport_subset.trans hW⟩
  exact formula_of_parallelogram hT (hχV _ (subset_univ _)) ν v (h₀ χ (hχV _ fun _ h ↦ h.1.1))
    (h₁ χ (hχV _ fun _ h ↦ h.1.2)) (h₂ χ (hχV _ fun _ h ↦ h.2))

private theorem levi_finsetSum {ι : Type*} (t : Finset ι) {f : ι → Cn (n + 1) → ℝ}
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (z v : Cn (n + 1)) :
    levi (fun x ↦ ∑ i ∈ t, f i x) z v = ∑ i ∈ t, levi (f i) z v := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [levi]
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    rw [levi_add (hf i).contDiffAt (ContDiff.sum fun j _ ↦ hf j).contDiffAt, ih]

/-- The formula near any point. -/
private theorem exists_nhd (hT : IsDefining T) (w₀ v : Cn (n + 1)) :
    ∃ V : Set (Cn (n + 1)), IsOpen V ∧ w₀ ∈ V ∧
      ∀ χ : Cn (n + 1) → ℝ, IsTest V χ → ∫ z, Real.log ‖T z‖ * levi χ z v =
        Real.pi / 2 * ∫ ζ, χ ζ * (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T := by
  by_cases hw : T w₀ = 0
  · exact exists_nhd_of_eq_zero hT hw v
  refine ⟨(zeroSet T)ᶜ, hT.isClosed_zeroSet.isOpen_compl, hw, fun χ hχ ↦ ?_⟩
  rw [integral_log_norm_mul_levi_eq_zero hT.isClosed_zeroSet.isOpen_compl
    hT.differentiable.differentiableOn (fun _ h ↦ h) hχ v]
  have h0 : ∫ ζ, χ ζ * (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem hT.isClosed_zeroSet.measurableSet] with ζ hζ
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hχ.tsupport_subset h hζ, zero_mul]
    rfl
  rw [h0, mul_zero]

private theorem exists_partition_test {χ : Cn (n + 1) → ℝ} (hχ : IsTest univ χ)
    {V : Cn (n + 1) → Set (Cn (n + 1))} (hV : ∀ z, IsOpen (V z)) (hz : ∀ z, z ∈ V z) :
    ∃ (t : Finset (Cn (n + 1))) (f : t → Cn (n + 1) → ℝ), (∀ i : t, IsTest (V i) (f i)) ∧
      χ = fun x ↦ ∑ i, f i x := by
  have hK : IsCompact (tsupport χ) := hχ.hasCompactSupport
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hV fun x _ ↦ mem_iUnion.2 ⟨x, hz x⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (modelWithCornersSelf ℝ (Cn (n + 1))) (isClosed_tsupport χ) (fun i : t ↦ V i)
    (fun i ↦ hV _) (ht.trans (by simp [iUnion_subtype]))
  refine ⟨t, fun i x ↦ ρ i x * χ x, fun i ↦ ⟨?_, hχ.hasCompactSupport.mul_left, ?_⟩, ?_⟩
  · exact (contMDiff_iff_contDiff.1 (ρ i).contMDiff).mul hχ.contDiff
  · exact (tsupport_mul_subset_left (f := ρ i) (g := χ)).trans (hρ i)
  · ext x
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ tsupport χ
    · rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- The Lelong–Poincaré formula for a smooth hypersurface `W` of `ℂⁿ⁺¹`, with the area of `W`:
`∂∂̄ log |T| (v, v̄) = (π/2) |⟨v, ν⟩|² dA`, `ν` the unit normal; `|⟨v, ν⟩| = |dT(v)| / |dT|`. -/
theorem lelongPoincare (hT : IsDefining T) {χ : Cn (n + 1) → ℝ} (hχ : IsTest univ χ)
    (v : Cn (n + 1)) :
    Integrable (fun ζ ↦ χ ζ * (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2) (surfaceArea T) ∧
    ∫ x, Real.log ‖T x‖ * levi χ x v =
      Real.pi / 2 * ∫ ζ, χ ζ * (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T := by
  refine ⟨integrable_surfaceArea hT hχ.contDiff.continuous hχ.hasCompactSupport v, ?_⟩
  choose V hV hz h using fun z ↦ exists_nhd hT z v
  obtain ⟨t, f, hf, hsum⟩ := exists_partition_test hχ hV hz
  have hf2 (i : t) : ContDiff ℝ 2 (f i) := (hf i).contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hl (i : t) : Integrable fun z ↦ Real.log ‖T z‖ * levi (f i) z v :=
    (locallyIntegrable_log_norm hT.differentiable
      hT.exists_ne_zero).integrable_smul_right_of_hasCompactSupport
      (continuous_levi (hf2 i) v) (hasCompactSupport_levi_apply (hf i).hasCompactSupport v)
  have hL : ∫ x, Real.log ‖T x‖ * levi χ x v = ∑ i, ∫ x, Real.log ‖T x‖ * levi (f i) x v := by
    rw [← integral_finsetSum _ fun i _ ↦ hl i]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hsum, levi_finsetSum _ hf2, Finset.mul_sum]
  have hR : ∫ ζ, χ ζ * (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T =
      ∑ i, ∫ ζ, f i ζ * (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T := by
    rw [← integral_finsetSum _ fun i _ ↦
      integrable_surfaceArea hT (hf i).contDiff.continuous (hf i).hasCompactSupport v]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hsum, Finset.sum_mul]
  rw [hL, hR, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h i (f i) (hf i)

/-- Integrability of `w(z) k(z - y)` for `y` in a ball. -/
private theorem integrable_prod_sub {μ : Measure (Cn (n + 1))} {r : ℝ}
    {k w : Cn (n + 1) → ℝ} (hk : Continuous k) (hks : HasCompactSupport k) (hwm : Measurable w)
    (hw : ∀ K, IsCompact K → IntegrableOn w K μ) :
    Integrable (fun p : Cn (n + 1) × Cn (n + 1) ↦ w p.1 * k (p.1 - p.2))
      (μ.prod (volume.restrict (ball (0 : Cn (n + 1)) r))) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Cn (n + 1)) r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨C, hC⟩ := hk.bounded_above_of_compact_support hks
  obtain ⟨R, hR⟩ := hks.isCompact.isBounded.subset_closedBall 0
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set g : Cn (n + 1) → ℝ := (closedBall (0 : Cn (n + 1)) (R + r)).indicator fun z ↦ C * ‖w z‖
  have h1 : IntegrableOn (fun z ↦ C * ‖w z‖) (closedBall (0 : Cn (n + 1)) (R + r)) μ :=
    (hw _ (isCompact_closedBall _ _)).norm.const_mul C
  have hg : Integrable g μ := h1.integrable_indicator measurableSet_closedBall
  refine (hg.mul_prod (integrable_const (1 : ℝ))).mono' ?_ ?_
  · exact (hwm.comp measurable_fst).aestronglyMeasurable.mul
      (hk.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  have hae : ∀ᵐ p ∂μ.prod (volume.restrict (ball (0 : Cn (n + 1)) r)),
      p.2 ∈ ball (0 : Cn (n + 1)) r :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_ball)
  filter_upwards [hae] with p hp
  rw [mul_one, norm_mul]
  by_cases h : p.1 - p.2 ∈ tsupport k
  · have : p.1 ∈ closedBall (0 : Cn (n + 1)) (R + r) := by
      have h1 := hR h
      rw [mem_closedBall_zero_iff] at h1 ⊢
      rw [mem_ball_zero_iff] at hp
      have := norm_add_le (p.1 - p.2) p.2
      rw [sub_add_cancel] at this
      linarith
    simp only [g, indicator_of_mem this]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport h, norm_zero, mul_zero]
    exact indicator_nonneg (fun z _ ↦ mul_nonneg hC0 (norm_nonneg _)) _

/-- Swapping the average over a ball with the pairing against `log |T|`. -/
private theorem integral_avg_log_mul_levi (hT : IsDefining T) {r : ℝ} {χ : Cn (n + 1) → ℝ}
    (hχ : IsTest univ χ) (v : Cn (n + 1)) :
    Integrable (fun x ↦ (∫ y in ball (0 : Cn (n + 1)) r, Real.log ‖T (x + y)‖) * levi χ x v) ∧
    ∫ x, (∫ y in ball (0 : Cn (n + 1)) r, Real.log ‖T (x + y)‖) * levi χ x v =
      ∫ y in ball (0 : Cn (n + 1)) r, ∫ z, Real.log ‖T z‖ * levi χ (z - y) v := by
  set ν := volume.restrict (ball (0 : Cn (n + 1)) r)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set F : Cn (n + 1) × Cn (n + 1) → ℝ := fun p ↦ Real.log ‖T p.1‖ * levi χ (p.1 - p.2) v with hF
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hFi : Integrable F (volume.prod ν) :=
    integrable_prod_sub (continuous_levi hχ2 v)
      (hasCompactSupport_levi_apply hχ.hasCompactSupport v)
      (Real.measurable_log.comp hT.differentiable.continuous.norm.measurable)
      fun K hK ↦ (locallyIntegrable_log_norm hT.differentiable
        hT.exists_ne_zero).integrableOn_isCompact hK
  have hmp := measurePreserving_add_prod (volume : Measure (Cn (n + 1))) ν
  have hG : Integrable (fun p : Cn (n + 1) × Cn (n + 1) ↦
      Real.log ‖T (p.1 + p.2)‖ * levi χ p.1 v) (volume.prod ν) := by
    refine (hmp.integrable_comp_of_integrable hFi).congr (.of_forall fun p ↦ ?_)
    simp [hF]
  have h1 (x : Cn (n + 1)) : (∫ y, Real.log ‖T (x + y)‖ ∂ν) * levi χ x v =
      ∫ y, Real.log ‖T (x + y)‖ * levi χ x v ∂ν := (integral_mul_const _ _).symm
  refine ⟨hG.integral_prod_left.congr (.of_forall fun x ↦ (h1 x).symm), ?_⟩
  simp_rw [h1]
  rw [integral_integral_swap hG]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  refine Eq.trans ?_ (integral_add_right_eq_self (fun z ↦ Real.log ‖T z‖ * levi χ (z - y) v) y)
  simp only [add_sub_cancel_right]

/-- Swapping the average over a ball with the integral on the hypersurface. -/
private theorem integral_avg_surfaceArea (hT : IsDefining T) {r : ℝ} {χ : Cn (n + 1) → ℝ}
    (hχ : IsTest univ χ) (v : Cn (n + 1)) :
    Integrable (fun ζ ↦ (∫ y in ball (0 : Cn (n + 1)) r, χ (ζ - y)) *
      (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2) (surfaceArea T) ∧
    ∫ ζ, (∫ y in ball (0 : Cn (n + 1)) r, χ (ζ - y)) *
        (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T =
      ∫ y in ball (0 : Cn (n + 1)) r, ∫ ζ, χ (ζ - y) *
        (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T := by
  set ν := volume.restrict (ball (0 : Cn (n + 1)) r)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have := isLocallyFiniteMeasure_surfaceArea hT
  set q : Cn (n + 1) → ℝ := fun ζ ↦ (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2 with hq
  have hd : Continuous (fderiv ℂ T) :=
    (hT.differentiable.contDiff_of_finiteDimensional (n := 1)).continuous_fderiv one_ne_zero
  have hqm : Measurable q :=
    ((hd.clm_apply continuous_const).norm.measurable.div hd.norm.measurable).pow_const 2
  have hqC (ζ : Cn (n + 1)) : ‖q ζ‖ ≤ ‖v‖ ^ 2 := by
    rw [hq, norm_pow, Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _)
        (by rw [mul_comm]; exact (fderiv ℂ T ζ).le_opNorm v)) 2
  have hH : Integrable (fun p : Cn (n + 1) × Cn (n + 1) ↦ χ (p.1 - p.2) * q p.1)
      ((surfaceArea T).prod ν) := by
    refine (integrable_prod_sub hχ.contDiff.continuous hχ.hasCompactSupport hqm fun K hK ↦ ?_).congr
      (.of_forall fun p ↦ mul_comm _ _)
    exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne hqm.aestronglyMeasurable
      (.of_forall hqC)
  have h1 (ζ : Cn (n + 1)) : (∫ y, χ (ζ - y) ∂ν) * q ζ = ∫ y, χ (ζ - y) * q ζ ∂ν :=
    (integral_mul_const _ _).symm
  refine ⟨hH.integral_prod_left.congr (.of_forall fun x ↦ (h1 x).symm), ?_⟩
  change ∫ ζ, (∫ y, χ (ζ - y) ∂ν) * q ζ ∂surfaceArea T = _
  simp_rw [h1]
  exact integral_integral_swap hH

private theorem setAverage_ball_eq (f : Cn (n + 1) → ℝ) (x : Cn (n + 1)) (r : ℝ) :
    ⨍ y in ball x r, f y = (volume.real (ball (0 : Cn (n + 1)) r))⁻¹ *
      ∫ y in ball (0 : Cn (n + 1)) r, f (x + y) ∧
    ⨍ y in ball x r, f y = (volume.real (ball (0 : Cn (n + 1)) r))⁻¹ *
      ∫ y in ball (0 : Cn (n + 1)) r, f (x - y) := by
  have hv : volume.real (ball x r) = volume.real (ball (0 : Cn (n + 1)) r) := by
    simp only [measureReal_def, Measure.addHaar_ball_center]
  have h1 := (measurePreserving_add_left (volume : Measure (Cn (n + 1))) x).setIntegral_preimage_emb
    (measurableEmbedding_addLeft x) f (ball x r)
  have h2 := (volume.measurePreserving_sub_left x).setIntegral_preimage_emb
    (MeasurableEquiv.subLeft x).measurableEmbedding f (ball x r)
  have e1 : (fun y ↦ x + y) ⁻¹' ball x r = ball (0 : Cn (n + 1)) r := by
    rw [preimage_add_ball, sub_self]
  have e2 : (fun y ↦ x - y) ⁻¹' ball x r = ball (0 : Cn (n + 1)) r := by
    ext y
    simp [dist_eq_norm]
  rw [e1] at h1
  rw [e2] at h2
  simp only [setAverage_eq, smul_eq_mul, hv]
  exact ⟨by rw [h1], by rw [h2]⟩

/-- The Lelong–Poincaré formula for a translate of the test function. -/
private theorem integral_log_mul_levi_sub (hT : IsDefining T) {χ : Cn (n + 1) → ℝ}
    (hχ : IsTest univ χ) (v y : Cn (n + 1)) :
    ∫ z, Real.log ‖T z‖ * levi χ (z - y) v = Real.pi / 2 *
      ∫ ζ, χ (ζ - y) * (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T := by
  have ht : IsTest univ fun z ↦ χ (z - y) :=
    ⟨hχ.contDiff.comp (contDiff_id.sub contDiff_const),
      hχ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight y), subset_univ _⟩
  rw [← (lelongPoincare hT ht v).2]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have hd : HasFDerivAt (𝕜 := ℂ) (fun z : Cn (n + 1) ↦ z - y) (.id ℂ _) z :=
    (hasFDerivAt_id z).sub_const y
  have han : AnalyticAt ℂ (fun z : Cn (n + 1) ↦ z - y) z := analyticAt_id.sub analyticAt_const
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  simp only [levi_comp_analyticAt (u := χ) (h := fun z ↦ z - y) hχ2.contDiffAt han, hd.fderiv,
    ContinuousLinearMap.id_apply]

/-- **The second formula of Proposition 4.1**, in the sense of currents: `√-1∂∂̄s_r` is `π` times
the current of `W` minus its average over balls of radius `r`, where `s_r(z)` is `log |T(z)|` minus
the average of `log |T|` on `B(z, r)`. (The factor `π` is missing in the paper, NOTEBOOK N-01.) -/
theorem prop41_levi (hT : IsDefining T) (r : ℝ) {χ : Cn (n + 1) → ℝ} (hχ : IsTest univ χ)
    (v : Cn (n + 1)) :
    ∫ x, (Real.log ‖T x‖ - ⨍ y in ball x r, Real.log ‖T y‖) * levi χ x v =
      Real.pi / 2 * ∫ ζ, (χ ζ - ⨍ y in ball ζ r, χ y) *
        (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T := by
  set c : ℝ := (volume.real (ball (0 : Cn (n + 1)) r))⁻¹
  obtain ⟨hA, hAeq⟩ := integral_avg_log_mul_levi (r := r) hT hχ v
  obtain ⟨hB, hBeq⟩ := integral_avg_surfaceArea (r := r) hT hχ v
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hl : Integrable fun z ↦ Real.log ‖T z‖ * levi χ z v :=
    (locallyIntegrable_log_norm hT.differentiable
      hT.exists_ne_zero).integrable_smul_right_of_hasCompactSupport
      (continuous_levi hχ2 v) (hasCompactSupport_levi_apply hχ.hasCompactSupport v)
  obtain ⟨hr1, heq⟩ := lelongPoincare hT hχ v
  have hLa : ∫ x, (Real.log ‖T x‖ - ⨍ y in ball x r, Real.log ‖T y‖) * levi χ x v =
      (∫ x, Real.log ‖T x‖ * levi χ x v) -
        c * ∫ x, (∫ y in ball (0 : Cn (n + 1)) r, Real.log ‖T (x + y)‖) * levi χ x v := by
    rw [← integral_const_mul, ← integral_sub hl (hA.const_mul c)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [(setAverage_ball_eq (fun y ↦ Real.log ‖T y‖) x r).1, c]
    ring
  have hRa : ∫ ζ, (χ ζ - ⨍ y in ball ζ r, χ y) *
        (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T =
      (∫ ζ, χ ζ * (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T) -
        c * ∫ ζ, (∫ y in ball (0 : Cn (n + 1)) r, χ (ζ - y)) *
          (‖fderiv ℂ T ζ v‖ / ‖fderiv ℂ T ζ‖) ^ 2 ∂surfaceArea T := by
    rw [← integral_const_mul, ← integral_sub hr1 (hB.const_mul c)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [(setAverage_ball_eq χ x r).2, c]
    ring
  rw [hLa, hRa, hAeq, hBeq, heq]
  simp_rw [integral_log_mul_levi_sub hT hχ v]
  rw [integral_const_mul]
  ring

end FH
