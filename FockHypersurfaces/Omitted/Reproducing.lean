/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Omitted.Discretize
public import FockHypersurfaces.Twisted
public import FockHypersurfaces.Interpolation
import FockHypersurfaces.Omitted.CanonicalProjection
import FockHypersurfaces.Omitted.CircleSum
import FockHypersurfaces.Omitted.WeightGauge
import FockHypersurfaces.Patching.Cover
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# A discrete reproducing formula in one variable

An entire function `F` of `BF^∞_φ` on `ℂ` is, up to a small error, the sum of its values at a
discrete set of points times fixed entire functions that are concentrated near these points; see
`blueprint/M21_Omitted.md`, D3, step 2.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace FH

open TauCeti

private lemma norm_apply_zero (x : Cn 1) : ‖x 0‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq (norm_nonneg _)]

private lemma single_apply_zero (x : Cn 1) : EuclideanSpace.single 0 (x 0) = x := by
  ext i
  rw [Subsingleton.elim i 0]
  simp

private lemma dist_add_single (a : Cn 1) (w : ℂ) :
    dist (a + EuclideanSpace.single 0 w) a = ‖w‖ := by
  simp [dist_eq_norm]

/-! ### The number of points of a separated set -/

/-- The integrals over the balls of radius `R` centred on a set with bounded overlap. -/
private lemma tsum_setLIntegral_le {s : Set (Cn 1)} [Countable s] {R : ℝ} {N : ℕ}
    (hN : ∀ z (t : Finset (Cn 1)), ↑t ⊆ s → (∀ a ∈ t, dist a z ≤ R) → t.card ≤ N)
    {w : Cn 1 → ℝ≥0∞} (hw : Measurable w) :
    ∑' a : s, ∫⁻ x in ball (a : Cn 1) R, w x ≤ N * ∫⁻ x, w x := by
  simp_rw [← lintegral_indicator measurableSet_ball]
  rw [← lintegral_tsum fun a ↦ (hw.indicator measurableSet_ball).aemeasurable,
    ← lintegral_const_mul _ hw]
  exact lintegral_mono fun x ↦ tsum_indicator_ball_le hN w x

/-- A sum of exponentials of the distances to the points of a separated set is bounded. -/
private lemma exists_tsum_exp_le {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : Set (Cn 1), s.Pairwise (fun a b ↦ δ ≤ dist a b) → Countable s →
      ∀ z : Cn 1, ∑' a : s, ENNReal.ofReal (Real.exp (-c * dist z a)) ≤ ENNReal.ofReal K := by
  obtain ⟨N, hN⟩ := exists_card_le 1 hδ 1
  set V := volume (ball (0 : Cn 1) 1) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  set J := ∫⁻ x : Cn 1, ENNReal.ofReal (Real.exp (-c * ‖x‖))
  have hJt : J ≠ ⊤ := (integrable_exp_neg_mul_norm hc).lintegral_lt_top.ne
  set K := ENNReal.ofReal (Real.exp c) * (N * J) / V with hK
  have hKt : K ≠ ⊤ := ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) hJt)) hV0
  refine ⟨K.toReal, ENNReal.toReal_nonneg, fun s hs _ z ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hKt, hK, ENNReal.le_div_iff_mul_le (.inl hV0) (.inl hVt),
    ← ENNReal.tsum_mul_right]
  have h1 (a : s) : ENNReal.ofReal (Real.exp (-c * dist z a)) * V ≤ ENNReal.ofReal (Real.exp c) *
      ∫⁻ x in ball (a : Cn 1) 1, ENNReal.ofReal (Real.exp (-c * dist z x)) := by
    rw [← lintegral_const_mul _ (by fun_prop), hV, ← Measure.addHaar_ball_center volume (a : Cn 1),
      ← setLIntegral_const]
    refine setLIntegral_mono (by fun_prop) fun x hx ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [mem_ball] at hx
    nlinarith [dist_triangle z a x, dist_comm x (a : Cn 1)]
  refine (tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl ((tsum_setLIntegral_le (hN s hs) (by fun_prop)).trans_eq ?_)
  have h2 := lintegral_sub_left_eq_self (μ := volume)
    (fun x : Cn 1 ↦ ENNReal.ofReal (Real.exp (-c * ‖x‖))) z
  simp only [← dist_eq_norm] at h2
  rw [h2]

/-! ### The cut-off functions and the Cauchy kernel -/

/-- A smooth cut-off supported in the closed unit ball around `a`. -/
private structure IsUnitBump (a : Cn 1) (D : ℝ) (β : Cn 1 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ β
  eq_zero : ∀ z, 1 < dist a z → β z = 0
  mem_Icc : ∀ z, β z ∈ Icc (0 : ℝ) 2
  norm_fderiv : ∀ z, ‖fderiv ℝ β z‖ ≤ D

private lemma norm_conjWirtingerDeriv_ofReal_le (β : Cn 1 → ℝ) {z : Cn 1}
    (hβ : DifferentiableAt ℝ β z) :
    ‖conjWirtingerDeriv (fun w ↦ (β w : ℂ)) z‖ ≤ ‖fderiv ℝ β z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  refine (norm_conjWirtingerDeriv_apply_le _ _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h : HasFDerivAt (fun w ↦ (β w : ℂ)) (ofRealCLM.comp (fderiv ℝ β z)) z :=
    ofRealCLM.hasFDerivAt.comp z hβ.hasFDerivAt
  rw [h.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (by rw [ofRealCLM_norm, one_mul])

variable {a : Cn 1} {D : ℝ} {β : Cn 1 → ℝ} {h : Cn 1 → ℂ}

private lemma IsUnitBump.contDiff_mul (hβ : IsUnitBump a D β)
    (hh : ∀ z, dist a z < 3 / 2 → ContDiffAt ℂ ∞ h z) :
    ContDiff ℝ ∞ fun z ↦ (β z : ℂ) * h z := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  by_cases hz : dist a z < 3 / 2
  · exact (ofRealCLM.contDiff.comp hβ.smooth).contDiffAt.mul ((hh z hz).restrict_scalars ℝ)
  have h1 : 1 < dist a z := by linarith
  have h0 : (fun z ↦ (β z : ℂ) * h z) =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.dist continuous_id)).mem_nhds
      h1] with y hy
    simp [hβ.eq_zero y hy]
  exact contDiffAt_const.congr_of_eventuallyEq h0

private lemma IsUnitBump.tsupport_mul (hβ : IsUnitBump a D β) (h : Cn 1 → ℂ) :
    tsupport (fun z ↦ (β z : ℂ) * h z) ⊆ closedBall a 1 := by
  refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
  rw [mem_closedBall']
  by_contra h1
  exact hz (by simp [hβ.eq_zero z (not_le.1 h1)])

private lemma IsUnitBump.norm_mul_le (hβ : IsUnitBump a D β) {ψ : Cn 1 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ z, dist a z < 3 / 2 → ContDiffAt ℂ ∞ h z)
    (hb : ∀ z, dist a z ≤ 1 → ‖h z‖ ≤ B * Real.exp (ψ z)) (z : Cn 1) :
    ‖(β z : ℂ) * h z‖ ≤ (2 + D) * B * Real.exp (ψ z) ∧
      ‖conjWirtingerDeriv (fun z ↦ (β z : ℂ) * h z) z‖ ≤ (2 + D) * B * Real.exp (ψ z) := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hβ.norm_fderiv z)
  by_cases hz : dist a z ≤ 1
  swap
  · have h0 : (fun z ↦ (β z : ℂ) * h z) =ᶠ[𝓝 z] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun hmem ↦
        hz (by simpa [dist_comm] using hβ.tsupport_mul h hmem)
    have h1 : conjWirtingerDeriv (fun z ↦ (β z : ℂ) * h z) z = 0 := by
      ext v
      simp [conjWirtingerDeriv_apply, h0.fderiv_eq]
    have h2 : (β z : ℂ) * h z = 0 := h0.self_of_nhds
    rw [h1, h2]
    simp only [norm_zero, and_self]
    positivity
  have hd : DifferentiableAt ℂ h z :=
    (hh z (by linarith)).differentiableAt (by simp)
  have hβd := hβ.smooth.differentiable (by simp) z
  have hβ2 : ‖(β z : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_of_nonneg (hβ.mem_Icc z).1]
    exact (hβ.mem_Icc z).2
  have hE : 0 ≤ B * Real.exp (ψ z) := by positivity
  constructor
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul (by linarith) (hb z hz) (norm_nonneg _) (by positivity)
  · have hc : DifferentiableAt ℝ (fun w ↦ (β w : ℂ)) z := ofRealCLM.differentiableAt.comp z hβd
    rw [conjWirtingerDeriv_mul_of_differentiableAt hc hd, norm_smul, mul_assoc,
      mul_comm (2 + D)]
    exact mul_le_mul (hb z hz) (((norm_conjWirtingerDeriv_ofReal_le β hβd).trans
      (hβ.norm_fderiv z)).trans (by linarith)) (norm_nonneg _) hE

/-- The bound for the projection of a cut-off of a function that is holomorphic near `a`. -/
private lemma IsUnitBump.norm_fockProj_le (hβ : IsUnitBump a D β) {ψ : Cn 1 → ℝ} {c C : ℝ}
    (hP : ∀ (g : Cn 1 → ℂ) (a : Cn 1) (A : ℝ), ContDiff ℝ ∞ g → 0 ≤ A →
      tsupport g ⊆ closedBall a 1 → (∀ z, ‖g z‖ ≤ A * Real.exp (ψ z)) →
      (∀ z, ‖conjWirtingerDeriv g z‖ ≤ A * Real.exp (ψ z)) →
      ∀ z, ‖fockProj ψ g z‖ * Real.exp (-ψ z) ≤ C * A * Real.exp (-c * dist z a))
    {B : ℝ} (hB : 0 ≤ B) (hh : ∀ z, dist a z < 3 / 2 → ContDiffAt ℂ ∞ h z)
    (hb : ∀ z, dist a z ≤ 1 → ‖h z‖ ≤ B * Real.exp (ψ z)) (z : Cn 1) :
    ‖fockProj ψ (fun z ↦ (β z : ℂ) * h z) z‖ * Real.exp (-ψ z) ≤
      C * ((2 + D) * B) * Real.exp (-c * dist z a) := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hβ.norm_fderiv z)
  exact hP _ a _ (hβ.contDiff_mul hh) (by positivity) (hβ.tsupport_mul h)
    (fun z ↦ (hβ.norm_mul_le hB hh hb z).1) (fun z ↦ (hβ.norm_mul_le hB hh hb z).2) z

/-- The `l`-th node on the circle of radius `2` around `a`. -/
private noncomputable def node (N l : ℕ) (a : Cn 1) : Cn 1 :=
  a + EuclideanSpace.single 0 (circleNode N l)

/-- The `l`-th term of the Riemann sum of Cauchy's formula, in the gauge `H`. -/
private noncomputable def cker (N l : ℕ) (H : Cn 1 → ℂ) (a z : Cn 1) : ℂ :=
  (N : ℂ)⁻¹ * (1 - (z - a) 0 / circleNode N l)⁻¹ * Complex.exp (H z - H (node N l a))

private lemma contDiffAt_cker (N l : ℕ) {H : Cn 1 → ℂ} (hH : Differentiable ℂ H) {z : Cn 1}
    (hz : dist a z < 2) : ContDiffAt ℂ ∞ (cker N l H a) z := by
  have h1 : ContDiffAt ℂ ∞ (fun z : Cn 1 ↦ (z - a) 0) z :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).contDiff.comp
      (contDiff_id.sub contDiff_const)).contDiffAt
  have h2 : 1 - (z - a) 0 / circleNode N l ≠ 0 := fun h ↦ by
    have h3 : (z - a) 0 = circleNode N l := by
      rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq] at h
      · exact h
      · exact norm_ne_zero_iff.1 (by rw [norm_circleNode]; norm_num)
    have h4 := congrArg norm h3
    rw [norm_apply_zero, ← dist_eq_norm, dist_comm, norm_circleNode] at h4
    linarith
  refine (contDiffAt_const.mul ((contDiffAt_const.sub (h1.div_const _)).inv h2)).mul ?_
  exact ((hH.contDiff_of_finiteDimensional (n := ∞)).contDiffAt.sub contDiffAt_const).cexp

private lemma norm_cker_le (N l : ℕ) (H : Cn 1 → ℂ) {z : Cn 1} (hz : dist a z ≤ 1) :
    ‖cker N l H a z‖ ≤ (N : ℝ)⁻¹ * 2 * Real.exp ((H z).re - (H (node N l a)).re) := by
  rw [cker, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_exp, sub_re]
  gcongr
  refine norm_inv_one_sub_div_le ?_ (norm_circleNode N l)
  rwa [norm_apply_zero, ← dist_eq_norm, dist_comm]

/-- The error of the Riemann sum of Cauchy's formula on the unit ball around `a`. -/
private lemma norm_sub_sum_cker_le {N : ℕ} (hN : N ≠ 0) {H F : Cn 1 → ℂ}
    (hH : Differentiable ℂ H) (hF : Differentiable ℂ F) {S : ℝ}
    (hS : ∀ x, dist x a ≤ 3 → ‖F x‖ * Real.exp (-(H x).re) ≤ S) {z : Cn 1} (hz : dist a z ≤ 1) :
    ‖F z - ∑ l : Fin N, F (node N l a) * cker N l H a z‖ ≤
      Real.exp (H z).re * (12 * Real.pi * S / N) := by
  set f : ℂ → ℂ := fun x ↦ F (a + EuclideanSpace.single 0 x) *
    Complex.exp (-H (a + EuclideanSpace.single 0 x)) with hf
  have hline : Differentiable ℂ fun x : ℂ ↦ a + EuclideanSpace.single (0 : Fin 1) x := by
    refine (differentiable_const a).add ?_
    have : (fun x : ℂ ↦ EuclideanSpace.single (0 : Fin 1) x) =
        fun x ↦ x • EuclideanSpace.single (0 : Fin 1) (1 : ℂ) := by
      funext x
      ext i
      simp [Subsingleton.elim i 0]
    change Differentiable ℂ fun x : ℂ ↦ EuclideanSpace.single (0 : Fin 1) x
    rw [this]
    fun_prop
  have hfd : Differentiable ℂ f := (hF.comp hline).mul (hH.comp hline).neg.cexp
  have hfS (x : ℂ) (hx : ‖x‖ ≤ 3) : ‖f x‖ ≤ S := by
    rw [hf]
    simp only [norm_mul, Complex.norm_exp, neg_re]
    exact hS _ (by rwa [dist_add_single])
  have hw : ‖(z - a) 0‖ ≤ 1 := by rwa [norm_apply_zero, ← dist_eq_norm, dist_comm]
  have key := norm_sub_sum_circleNode_le hfd hfS hw hN
  have hz' : a + EuclideanSpace.single 0 ((z - a) 0) = z := by
    rw [single_apply_zero, add_sub_cancel]
  have he : F z - ∑ l : Fin N, F (node N l a) * cker N l H a z =
      Complex.exp (H z) * (f ((z - a) 0) - ∑ l ∈ Finset.range N,
        (N : ℂ)⁻¹ * (1 - (z - a) 0 / circleNode N l)⁻¹ * f (circleNode N l)) := by
    rw [Fin.sum_univ_eq_sum_range fun l ↦ F (node N l a) * cker N l H a z, mul_sub,
      Finset.mul_sum]
    congr 1
    · simp only [hf, hz']
      rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [cker, hf, node, sub_eq_add_neg (H z), Complex.exp_add]
      ring
  rw [he, norm_mul, Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left key (Real.exp_pos _).le

/-! ### Recovering a function from the projections of its pieces -/

/-- The sum of the cut-offs over the points near `z`. -/
private lemma exists_cutoff_sum {s : Set (Cn 1)} {χ : Cn 1 → Cn 1 → ℝ} {Nov : ℕ} {D : ℝ}
    (hD : 0 ≤ D) (hχ : ∀ a ∈ s, IsUnitBump a D (χ a))
    (hcount : ∀ z (t : Finset (Cn 1)), ↑t ⊆ s → (∀ a ∈ t, dist a z ≤ 2) → t.card ≤ Nov)
    (hone : ∀ z (t : Finset (Cn 1)), ↑t ⊆ s → (∀ a ∈ s, dist a z ≤ 1 → a ∈ t) →
      ∑ a ∈ t, χ a z = 1)
    (T : Finset s) {z : Cn 1} {ρ : ℝ} (hT : ∀ a : s, dist (a : Cn 1) z ≤ ρ + 1 → a ∈ T) :
    (∀ w ∈ ball z ρ, ∑ a ∈ T, (χ a w : ℂ) = 1) ∧
      ∀ w, ‖conjWirtingerDeriv (fun w ↦ ∑ a ∈ T, (χ a w : ℂ)) w‖ ≤ Nov * D := by
  classical
  refine ⟨fun w hw ↦ ?_, fun w ↦ ?_⟩
  · have hsub : ↑(T.map (Function.Embedding.subtype (· ∈ s))) ⊆ s := by
      intro b hb
      obtain ⟨c, _, rfl⟩ := Finset.mem_map.1 hb
      exact c.property
    have := hone w _ hsub fun b hb hbw ↦ Finset.mem_map.2 ⟨⟨b, hb⟩, hT _ (by
      rw [mem_ball] at hw
      linarith [dist_triangle b w z]), rfl⟩
    rw [Finset.sum_map] at this
    exact_mod_cast this
  have hd (a : s) : DifferentiableAt ℝ (χ a) w :=
    (hχ a a.property).smooth.differentiable (by simp) w
  have he : (fun w ↦ ∑ a ∈ T, (χ a w : ℂ)) = fun w ↦ ((∑ a ∈ T, χ a w : ℝ) : ℂ) := by
    simp
  rw [he]
  refine (norm_conjWirtingerDeriv_ofReal_le _ (DifferentiableAt.fun_sum fun a _ ↦ hd a)).trans ?_
  rw [fderiv_fun_sum fun a _ ↦ hd a]
  have h0 (a : s) (ha : ¬dist (a : Cn 1) w ≤ 2) : fderiv ℝ (χ a) w = 0 := by
    have : χ a =ᶠ[𝓝 w] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_const.dist continuous_id)).mem_nhds
        (show 1 < dist (a : Cn 1) w by linarith)] with y hy using (hχ a a.property).eq_zero y hy
    simp [this.fderiv_eq]
  rw [← Finset.sum_filter_of_ne (p := fun a : s ↦ dist (a : Cn 1) w ≤ 2)
    fun a _ ha ↦ not_not.1 fun h ↦ ha (h0 a h)]
  refine (norm_sum_le_of_le _ (n := fun _ ↦ D)
    fun (a : s) _ ↦ (hχ a a.property).norm_fderiv w).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hD
  rw [← Finset.card_map (Function.Embedding.subtype (· ∈ s))]
  refine hcount w _ (fun b hb ↦ ?_) fun b hb ↦ ?_
  · obtain ⟨c, _, rfl⟩ := Finset.mem_map.1 hb
    exact c.property
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hb
    exact (Finset.mem_filter.1 hc).2

/-- A sum that converges absolutely has the limit of its sums over the points in large balls. -/
private lemma hasSum_of_tendsto_balls {s : Set (Cn 1)} (z : Cn 1)
    (hfin : ∀ R, (s ∩ closedBall z R).Finite) {f : s → ℂ} {l : ℂ} (hf : Summable f)
    (h : ∀ T : ℕ → Finset s, (∀ (k : ℕ) (a : s), dist (a : Cn 1) z ≤ k → a ∈ T k) →
      Tendsto (fun k ↦ ∑ a ∈ T k, f a) atTop (𝓝 l)) : HasSum f l := by
  classical
  have hfin' (k : ℕ) : {a : s | dist (a : Cn 1) z ≤ k}.Finite :=
    ((hfin k).preimage Subtype.val_injective.injOn).subset fun a ha ↦ ⟨a.property, ha⟩
  set T : ℕ → Finset s := fun k ↦ (hfin' k).toFinset with hT
  have hTa : Tendsto T atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun i j hij a ha ↦ ?_) fun a ↦ ?_
    · simp only [hT, Finite.mem_toFinset, mem_ofPred_eq] at ha ⊢
      exact ha.trans (by exact_mod_cast hij)
    · obtain ⟨k, hk⟩ := exists_nat_ge (dist (a : Cn 1) z)
      exact ⟨k, by simpa [hT] using hk⟩
  have h1 := h T fun k a ha ↦ by simpa [hT] using ha
  rw [tendsto_nhds_unique h1 (hf.hasSum.comp hTa)]
  exact hf.hasSum

private lemma summable_of_norm_mul_exp_le {ι : Type*} {f : ι → ℂ} {d : ι → ℝ} {t K c : ℝ}
    (hd : Summable fun i ↦ Real.exp (-c * d i))
    (h : ∀ i, ‖f i‖ * Real.exp t ≤ K * Real.exp (-c * d i)) : Summable f := by
  refine Summable.of_norm_bounded (hd.mul_left (K * Real.exp (-t))) fun i ↦ ?_
  have := mul_le_mul_of_nonneg_right (h i) (Real.exp_pos (-t)).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
  exact this.trans_eq (by ring)

/-- An entire function of `BF^∞` is the sum of the projections of its pieces. -/
private lemma hasSum_fockProj {s : Set (Cn 1)} {χ : Cn 1 → Cn 1 → ℝ} {Nov : ℕ} {D : ℝ}
    (hD : 0 ≤ D) (hχ : ∀ a ∈ s, IsUnitBump a D (χ a))
    (hcount : ∀ z (t : Finset (Cn 1)), ↑t ⊆ s → (∀ a ∈ t, dist a z ≤ 2) → t.card ≤ Nov)
    (hone : ∀ z (t : Finset (Cn 1)), ↑t ⊆ s → (∀ a ∈ s, dist a z ≤ 1 → a ∈ t) →
      ∑ a ∈ t, χ a z = 1)
    (hfin : ∀ z R, (s ∩ closedBall z R).Finite) {ψ : Cn 1 → ℝ} {m c C : ℝ} (hm : 0 < m)
    (hc : 0 < c) (hψ : ContDiff ℝ ∞ ψ) (hψm : ∀ z v, m * ‖v‖ ^ 2 ≤ levi ψ z v)
    (hP : ∀ (F X : Cn 1 → ℂ) (z : Cn 1) (ρ S D : ℝ), Differentiable ℂ F → ContDiff ℝ ∞ X →
      HasCompactSupport X → 1 ≤ ρ → (∀ w ∈ ball z ρ, X w = 1) →
      (∀ w, ‖conjWirtingerDeriv X w‖ ≤ D) → (∀ w, ‖F w‖ * Real.exp (-ψ w) ≤ S) →
      ‖F z - fockProj ψ (fun w ↦ X w * F w) z‖ * Real.exp (-ψ z) ≤
        C * (S * D) * Real.exp (-c * ρ))
    {F : Cn 1 → ℂ} (hF : Differentiable ℂ F) {S : ℝ} (hS : ∀ w, ‖F w‖ * Real.exp (-ψ w) ≤ S)
    (z : Cn 1) (hsum : Summable fun a : s ↦ fockProj ψ (fun w ↦ (χ a w : ℂ) * F w) z) :
    HasSum (fun a : s ↦ fockProj ψ (fun w ↦ (χ a w : ℂ) * F w) z) (F z) := by
  classical
  refine hasSum_of_tendsto_balls z (hfin z) hsum fun T hT ↦ ?_
  have hFc : ContDiff ℝ ∞ F := (hF.contDiff_of_finiteDimensional (n := ∞)).restrict_scalars ℝ
  have hcut (a : s) : ContDiff ℝ ∞ (fun w ↦ (χ a w : ℂ)) ∧
      HasCompactSupport (fun w ↦ (χ a w : ℂ)) := by
    refine ⟨ofRealCLM.contDiff.comp (hχ a a.property).smooth,
      (isCompact_closedBall (a : Cn 1) 1).of_isClosed_subset (isClosed_tsupport _) ?_⟩
    simpa using (hχ a a.property).tsupport_mul fun _ ↦ 1
  have hsplit (k : ℕ) : ∑ a ∈ T k, fockProj ψ (fun w ↦ (χ a w : ℂ) * F w) z =
      fockProj ψ (fun w ↦ (∑ a ∈ T k, (χ a w : ℂ)) * F w) z := by
    have h := fockProj_sum hm hψ hψm (T k) (fun _ ↦ 1) (fun (a : s) w ↦ (χ a w : ℂ) * F w)
      (fun a _ ↦ (hcut a).1.mul hFc) (fun a _ ↦ (hcut a).2.mul_right) z
    simp only [one_mul] at h
    simp only [Finset.sum_mul, h]
  have hbound : ∀ᶠ k : ℕ in atTop, ‖∑ a ∈ T k, fockProj ψ (fun w ↦ (χ a w : ℂ) * F w) z - F z‖ ≤
      C * (S * (Nov * D)) * Real.exp (-c * (k - 1)) * Real.exp (ψ z) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨h1, h2⟩ := exists_cutoff_sum hD hχ hcount hone (T k) (z := z) (ρ := k - 1)
      fun a ha ↦ hT k a (by linarith)
    have hXc : HasCompactSupport fun w ↦ ∑ a ∈ T k, (χ a w : ℂ) := by
      have := HasCompactSupport.finset_sum (s := T k) fun a _ ↦ (hcut a).2
      simpa only [Finset.sum_fn] using this
    have h := hP F _ z (k - 1) S (Nov * D) hF (ContDiff.sum fun a _ ↦ (hcut a).1) hXc
      (by linarith) h1 h2 hS
    rw [hsplit, norm_sub_rev]
    have h3 := mul_le_mul_of_nonneg_right h (Real.exp_pos (ψ z)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hbound ?_
  have h1 : Tendsto (fun k : ℕ ↦ -c * ((k : ℝ) - 1)) atTop atBot :=
    (tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg
      (neg_neg_of_pos hc)
  simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul (C * (S * (Nov * D)))).mul_const
    (Real.exp (ψ z))

/-- The sup of `|F| e^{-φ}` near `a` is controlled by an integral over a ball around `a`. -/
private lemma exists_sup_le_setIntegral {m M : ℝ} {φ : Cn 1 → ℝ} (hφ : IsWeight m M φ) :
    ∃ C : ℝ≥0, ∀ F : Cn 1 → ℂ, Differentiable ℂ F → ∀ a : Cn 1, ∃ S : ℝ, 0 ≤ S ∧
      ENNReal.ofReal S ≤ C * ∫⁻ x in ball a 4, ENNReal.ofReal (‖F x‖ * Real.exp (-φ x)) ∧
      ∀ x, dist x a ≤ 3 → ‖F x‖ * Real.exp (-φ x) ≤ S := by
  obtain ⟨C, hC⟩ := exists_ofReal_le_lintegral_ball hφ (q := 1) (R := 1) one_pos one_pos
  refine ⟨C, fun F hF a ↦ ?_⟩
  set I := ∫⁻ x in ball a 4, ENNReal.ofReal (‖F x‖ * Real.exp (-φ x))
  have hIt : I ≠ ⊤ := by
    have hcont : Continuous fun x ↦ ‖F x‖ * Real.exp (-φ x) :=
      hF.continuous.norm.mul hφ.continuous.neg.rexp
    exact (((hcont.continuousOn.integrableOn_compact (isCompact_closedBall a 4)).mono_set
      ball_subset_closedBall).lintegral_lt_top).ne
  have hCI : (C : ℝ≥0∞) * I ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hIt
  refine ⟨(C * I).toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hCI).le, fun x hx ↦ ?_⟩
  refine (ENNReal.ofReal_le_iff_le_toReal hCI).1 ?_
  have h := hC F hF x
  simp only [Real.rpow_one] at h
  refine h.trans (mul_le_mul' le_rfl (lintegral_mono_set fun y hy ↦ ?_))
  rw [mem_ball] at hy ⊢
  linarith [dist_triangle y x a]

/-- The sum over the net of the local integrals, weighted by the decay, is at most the integral
with the decaying kernel. -/
private lemma tsum_exp_mul_setLIntegral_le {s : Set (Cn 1)} [Countable s] {N : ℕ}
    (hN : ∀ z (t : Finset (Cn 1)), ↑t ⊆ s → (∀ a ∈ t, dist a z ≤ 4) → t.card ≤ N)
    {c : ℝ} (hc : 0 ≤ c) {f : Cn 1 → ℝ} (hf : Continuous f) (z : Cn 1) :
    ∑' a : s, ENNReal.ofReal (Real.exp (-c * dist z a)) *
        ∫⁻ x in ball (a : Cn 1) 4, ENNReal.ofReal (f x) ≤
      ENNReal.ofReal (Real.exp (c * 4)) * (N *
        ∫⁻ x, ENNReal.ofReal (Real.exp (-c * dist z x) * f x)) := by
  have hm : Measurable fun x ↦ ENNReal.ofReal (Real.exp (-c * dist z x) * f x) := by fun_prop
  have h1 (a : s) : ENNReal.ofReal (Real.exp (-c * dist z a)) *
      ∫⁻ x in ball (a : Cn 1) 4, ENNReal.ofReal (f x) ≤ ENNReal.ofReal (Real.exp (c * 4)) *
        ∫⁻ x in ball (a : Cn 1) 4, ENNReal.ofReal (Real.exp (-c * dist z x) * f x) := by
    rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ hm]
    refine setLIntegral_mono (by fun_prop) fun x hx ↦ ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos (c * 4)).le, ← Real.exp_add]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_rfl
    rw [mem_ball] at hx
    nlinarith [dist_triangle z a x, dist_comm x (a : Cn 1)]
  refine (tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (tsum_setLIntegral_le hN hm)

/-! ### The atoms and the errors -/

private lemma contDiffAt_of_differentiable {F : Cn 1 → ℂ} (hF : Differentiable ℂ F) (z : Cn 1) :
    ContDiffAt ℂ ∞ F z :=
  (hF.contDiff_of_finiteDimensional (n := ∞)).contDiffAt

/-- The bound of the Cauchy kernel in the weight. -/
private lemma norm_cker_le_weight {N l : ℕ} {H : Cn 1 → ℂ} {φ ψ : Cn 1 → ℝ} {G P : ℝ}
    (hH : ∀ x, dist x a < 4 → |φ x - (H x).re| ≤ G) (hψ : ∀ x, |ψ x - φ x| ≤ P)
    {z : Cn 1} (hz : dist a z ≤ 1) :
    ‖cker N l H a z‖ ≤
      (N : ℝ)⁻¹ * 2 * Real.exp (2 * G + P) * Real.exp (-φ (node N l a)) * Real.exp (ψ z) := by
  refine (norm_cker_le N l H hz).trans ?_
  simp only [mul_assoc ((N : ℝ)⁻¹ * 2), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h1 := abs_le.1 (hH z (by rw [dist_comm]; linarith))
  have h2 := abs_le.1 (hH (node N l a)
    (by rw [node, dist_add_single, norm_circleNode]; norm_num))
  have h3 := abs_le.1 (hψ z)
  linarith [h1.1, h2.2, h3.1]

/-- The bound of the error of the Riemann sum in the weight. -/
private lemma norm_sub_sum_cker_le_weight {N : ℕ} (hN : N ≠ 0) {H F : Cn 1 → ℂ}
    (hHd : Differentiable ℂ H) (hF : Differentiable ℂ F) {φ ψ : Cn 1 → ℝ} {G P S : ℝ}
    (hH : ∀ x, dist x a < 4 → |φ x - (H x).re| ≤ G) (hψ : ∀ x, |ψ x - φ x| ≤ P) (hS0 : 0 ≤ S)
    (hS : ∀ x, dist x a ≤ 3 → ‖F x‖ * Real.exp (-φ x) ≤ S) {z : Cn 1} (hz : dist a z ≤ 1) :
    ‖F z - ∑ l : Fin N, F (node N l a) * cker N l H a z‖ ≤
      Real.exp (2 * G + P) * (12 * Real.pi) * S / N * Real.exp (ψ z) := by
  have hS' (x : Cn 1) (hx : dist x a ≤ 3) :
      ‖F x‖ * Real.exp (-(H x).re) ≤ S * Real.exp G := by
    have h1 := abs_le.1 (hH x (by linarith))
    calc ‖F x‖ * Real.exp (-(H x).re) ≤ ‖F x‖ * (Real.exp (-φ x) * Real.exp G) := by
          rw [← Real.exp_add]
          gcongr
          linarith [h1.2]
      _ ≤ S * Real.exp G := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hS x hx) (Real.exp_pos _).le
  refine (norm_sub_sum_cker_le hN hHd hF hS' hz).trans ?_
  have h1 := abs_le.1 (hH z (by rw [dist_comm]; linarith))
  have h3 := abs_le.1 (hψ z)
  have h4 : Real.exp (H z).re ≤ Real.exp G * Real.exp P * Real.exp (ψ z) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith [h1.1, h3.1]
  refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq ?_
  rw [two_mul, Real.exp_add, Real.exp_add]
  ring

/-- The projection of `χ F` is the projection of the error plus the sum of the atoms. -/
private lemma fockProj_eq_add_sum {N : ℕ} {D : ℝ} {β : Cn 1 → ℝ} (hβ : IsUnitBump a D β)
    {H F : Cn 1 → ℂ} (hH : Differentiable ℂ H) (hF : Differentiable ℂ F) {ψ : Cn 1 → ℝ} {m : ℝ}
    (hm : 0 < m) (hψ : ContDiff ℝ ∞ ψ) (hψm : ∀ z v, m * ‖v‖ ^ 2 ≤ levi ψ z v) (z : Cn 1) :
    fockProj ψ (fun w ↦ (β w : ℂ) * F w) z =
      fockProj ψ (fun w ↦ (β w : ℂ) *
        (F w - ∑ l : Fin N, F (node N l a) * cker N l H a w)) z +
      ∑ l : Fin N, F (node N l a) * fockProj ψ (fun w ↦ (β w : ℂ) * cker N l H a w) z := by
  set k : Option (Fin N) → ℂ := fun o ↦ o.elim 1 fun l ↦ F (node N l a) with hk
  set g : Option (Fin N) → Cn 1 → ℂ := fun o ↦ o.elim
    (fun w ↦ (β w : ℂ) * (F w - ∑ l : Fin N, F (node N l a) * cker N l H a w))
    (fun l w ↦ (β w : ℂ) * cker N l H a w) with hg
  have hck (l : Fin N) (w : Cn 1) (hw : dist a w < 3 / 2) : ContDiffAt ℂ ∞ (cker N l H a) w :=
    contDiffAt_cker N l hH (by linarith)
  have herr : ∀ w, dist a w < 3 / 2 → ContDiffAt ℂ ∞
      (fun w ↦ F w - ∑ l : Fin N, F (node N l a) * cker N l H a w) w := fun w hw ↦
    (contDiffAt_of_differentiable hF w).sub
      (ContDiffAt.sum fun (l : Fin N) _ ↦ contDiffAt_const.mul (hck l w hw))
  have hgs (o : Option (Fin N)) : ContDiff ℝ ∞ (g o) := by
    cases o with
    | none => exact hβ.contDiff_mul herr
    | some l => exact hβ.contDiff_mul (hck l)
  have hgc (o : Option (Fin N)) : HasCompactSupport (g o) := by
    refine (isCompact_closedBall a 1).of_isClosed_subset (isClosed_tsupport _) ?_
    cases o <;> exact hβ.tsupport_mul _
  have h := fockProj_sum hm hψ hψm Finset.univ k g (fun o _ ↦ hgs o) (fun o _ ↦ hgc o) z
  have he : (fun w ↦ ∑ o, k o * g o w) = fun w ↦ (β w : ℂ) * F w := by
    funext w
    simp only [hk, hg, Fintype.sum_option, Option.elim_none, Option.elim_some, one_mul,
      mul_left_comm (F _), ← Finset.mul_sum]
    ring
  rw [he] at h
  rw [h, Fintype.sum_option]
  simp only [hk, hg, Option.elim_none, Option.elim_some, one_mul]

/-! ### Bookkeeping for the sums -/

private lemma mul_exp_neg_le_of_near {x p q P R : ℝ} (hx : 0 ≤ x) (h : |q - p| ≤ P)
    (hR : x * Real.exp (-q) ≤ R) : x * Real.exp (-p) ≤ Real.exp P * R := by
  have h1 := abs_le.1 h
  calc x * Real.exp (-p) ≤ x * (Real.exp P * Real.exp (-q)) := by
        rw [← Real.exp_add]
        gcongr
        linarith [h1.2]
    _ = Real.exp P * (x * Real.exp (-q)) := by ring
    _ ≤ Real.exp P * R := mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le

private lemma norm_mul_exp_le_of_atom {x p q f P C D E i c d d' : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hi : i ≤ 1) {e : ℂ} (hx : |q - p| ≤ P)
    (h : ‖e‖ * Real.exp (-q) ≤ C * ((2 + D) * (i * 2 * E * Real.exp (-f))) * Real.exp (-c * d))
    (hd : Real.exp (-c * d) ≤ Real.exp x * Real.exp (-c * d')) :
    ‖e‖ * Real.exp (f - p) ≤
      Real.exp P * C * ((2 + D) * (2 * E)) * Real.exp x * Real.exp (-c * d') := by
  have h1 := mul_exp_neg_le_of_near (norm_nonneg e) hx h
  have h2 : C * ((2 + D) * (i * 2 * E * Real.exp (-f))) * Real.exp (-c * d) ≤
      C * ((2 + D) * (2 * E * Real.exp (-f))) * (Real.exp x * Real.exp (-c * d')) := by
    have : i * 2 * E ≤ 2 * E :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left zero_le_two hi) hE
    gcongr
  have h3 := mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2
    (Real.exp_pos P).le)) (Real.exp_pos f).le
  rw [sub_eq_neg_add, add_comm, Real.exp_add, ← mul_assoc, mul_right_comm]
  rw [mul_right_comm] at h3
  refine (le_of_eq (by ring)).trans (h3.trans_eq ?_)
  rw [Real.exp_neg f]
  field_simp

private lemma summable_of_tsum_ofReal_le {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {K : ℝ}
    (h : ∑' i, ENNReal.ofReal (f i) ≤ ENNReal.ofReal K) : Summable f := by
  refine (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)).congr fun i ↦ ?_
  exact ENNReal.toReal_ofReal (hf i)

private lemma tsum_node_le {s : Set (Cn 1)} {N : ℕ} {c K : ℝ} (hc : 0 ≤ c) {z : Cn 1}
    (h : ∑' a : s, ENNReal.ofReal (Real.exp (-c * dist z a)) ≤ ENNReal.ofReal K) :
    ∑' i : s × Fin N, ENNReal.ofReal (Real.exp (-c * dist z (node N i.2 i.1))) ≤
      ENNReal.ofReal (N * Real.exp (c * 2) * K) := by
  have h1 (a : s) (l : Fin N) : ENNReal.ofReal (Real.exp (-c * dist z (node N l a))) ≤
      ENNReal.ofReal (Real.exp (c * 2)) * ENNReal.ofReal (Real.exp (-c * dist z a)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 := dist_triangle z (node N l a) a
    rw [node, dist_add_single, norm_circleNode] at h2
    rw [node]
    nlinarith
  rw [tsum_prod']
  refine (tsum_le_tsum fun a ↦ (tsum_fintype _).trans_le
    (Finset.sum_le_sum fun l _ ↦ h1 a l)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast, mul_assoc]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl h)

private lemma ofReal_const_le {K E η : ℝ} {Cs : ℝ≥0} {N : ℕ} {J : ℝ≥0∞} (hK : 0 ≤ K)
    (hE : 0 ≤ E) (h : K * Cs * E * N ≤ η) :
    ENNReal.ofReal K * Cs * (ENNReal.ofReal E * (N * J)) ≤ ENNReal.ofReal η * J := by
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul hK,
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl

private lemma exists_bound_of_memFock {φ : Cn 1 → ℝ} {F : Cn 1 → ℂ} (hF : MemFock φ ∞ F) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ x, ‖F x‖ * Real.exp (-φ x) ≤ S := by
  have h := hF.2
  simp only [fockNorm, ite_true] at h
  refine ⟨_, ENNReal.toReal_nonneg, fun x ↦ (ENNReal.ofReal_le_iff_le_toReal h.ne).1 ?_⟩
  exact le_iSup (fun z ↦ ENNReal.ofReal (‖F z‖ * Real.exp (-φ z))) x

private lemma ofReal_norm_mul_le_tsum {ι : Type*} {d : ι → ℂ} {l : ℂ} (hd : HasSum d l) {w : ℝ}
    (hw : 0 ≤ w) {b : ι → ℝ} (hb : ∀ i, ‖d i‖ * w ≤ b i) :
    ENNReal.ofReal (‖l‖ * w) ≤ ∑' i, ENNReal.ofReal (b i) := by
  have hn : Summable fun i ↦ ‖d i‖ := summable_norm_iff.2 hd.summable
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (hd.tsum_eq ▸ norm_tsum_le_tsum_norm hn) hw)).trans ?_
  rw [← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) (hn.mul_right w)]
  exact tsum_le_tsum fun i ↦ ENNReal.ofReal_le_ofReal (hb i)

private lemma tsum_le_of_local {s : Set (Cn 1)} {S : s → ℝ} {I : s → ℝ≥0∞} {Cs : ℝ≥0} {c K : ℝ}
    {z : Cn 1} {R J : ℝ≥0∞} (hK : 0 ≤ K) (hS : ∀ a, ENNReal.ofReal (S a) ≤ Cs * I a)
    (h : ∑' a : s, ENNReal.ofReal (Real.exp (-c * dist z a)) * I a ≤ R * J) :
    ∑' a : s, ENNReal.ofReal (K * S a * Real.exp (-c * dist z a)) ≤
      ENNReal.ofReal K * Cs * (R * J) := by
  have h1 (a : s) : ENNReal.ofReal (K * S a * Real.exp (-c * dist z a)) ≤
      ENNReal.ofReal K * Cs * (ENNReal.ofReal (Real.exp (-c * dist z a)) * I a) := by
    rw [ENNReal.ofReal_mul' (Real.exp_pos _).le, ENNReal.ofReal_mul hK]
    refine (mul_le_mul' (mul_le_mul' le_rfl (hS a)) le_rfl).trans_eq ?_
    ring
  refine (tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl h

/-! ### The data of the construction -/

/-- A `1/4`-separated net of `ℂ` with its partition of unity; the constants are universal. -/
private lemma exists_net : ∃ (s : Set (Cn 1)) (χ : Cn 1 → Cn 1 → ℝ) (Nov : ℕ) (D : ℝ), 0 ≤ D ∧
    s.Pairwise (fun a b ↦ 1 / 4 ≤ dist a b) ∧ Countable s ∧ (∀ a ∈ s, IsUnitBump a D (χ a)) ∧
    (∀ z (t : Finset (Cn 1)), ↑t ⊆ s → (∀ a ∈ t, dist a z ≤ 2) → t.card ≤ Nov) ∧
    ∀ z (t : Finset (Cn 1)), ↑t ⊆ s → (∀ a ∈ s, dist a z ≤ 1 → a ∈ t) →
      ∑ a ∈ t, χ a z = 1 := by
  obtain ⟨Nov, D, hD, hpart⟩ := exists_partition 1 (ρ := 2) two_pos
  obtain ⟨s, _, hs, hcov⟩ := exists_separated_net (univ : Set (Cn 1)) (δ := 1 / 4) (by norm_num)
  obtain ⟨hcount, χ, hχs, hχ0, hχI, hχd, hχ1⟩ := hpart s (by norm_num; exact hs)
  refine ⟨s, χ, Nov, D, hD, hs, ?_, fun a ha ↦
    ⟨hχs a, fun z hz ↦ hχ0 a z (by linarith), hχI a, hχd a ha⟩, hcount, fun z t ht htm ↦ ?_⟩
  · exact (IsSeparatedSet.countable (δ := 1 / 4) (A := s)
      ⟨by norm_num, fun a ha b hb hab ↦ hs ha hb hab⟩).to_subtype
  · obtain ⟨b, hb, hbz⟩ := hcov z (mem_univ z)
    rw [dist_comm] at hbz
    exact hχ1 z t ht (fun a ha haz ↦ htm a ha (by linarith)) ⟨b, hb, by linarith⟩

/-- The atoms are concentrated near their nodes, after normalisation by the weight. -/
private lemma norm_atom_le {N : ℕ} (hN : N ≠ 0) {D C c G P : ℝ} {β φ ψ : Cn 1 → ℝ}
    (hβ : IsUnitBump a D β) (hC : 0 ≤ C) (hc : 0 ≤ c) {H : Cn 1 → ℂ} (hH : Differentiable ℂ H)
    (hHb : ∀ x, dist x a < 4 → |φ x - (H x).re| ≤ G) (hnear : ∀ x, |ψ x - φ x| ≤ P)
    (hPg : ∀ (g : Cn 1 → ℂ) (a : Cn 1) (A : ℝ), ContDiff ℝ ∞ g → 0 ≤ A →
      tsupport g ⊆ closedBall a 1 → (∀ z, ‖g z‖ ≤ A * Real.exp (ψ z)) →
      (∀ z, ‖conjWirtingerDeriv g z‖ ≤ A * Real.exp (ψ z)) →
      ∀ z, ‖fockProj ψ g z‖ * Real.exp (-ψ z) ≤ C * A * Real.exp (-c * dist z a))
    (l : ℕ) (z : Cn 1) :
    ‖fockProj ψ (fun w ↦ (β w : ℂ) * cker N l H a w) z‖ * Real.exp (φ (node N l a) - φ z) ≤
      Real.exp P * C * ((2 + D) * (2 * Real.exp (2 * G + P))) * Real.exp (c * 2) *
        Real.exp (-c * dist z (node N l a)) := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hβ.norm_fderiv 0)
  have hNinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hN)
  have h := hβ.norm_fockProj_le hPg
    (B := (N : ℝ)⁻¹ * 2 * Real.exp (2 * G + P) * Real.exp (-φ (node N l a))) (by positivity)
    (fun w hw ↦ contDiffAt_cker N l hH (by linarith))
    (fun w hw ↦ norm_cker_le_weight hHb hnear hw) z
  refine norm_mul_exp_le_of_atom hC hD (by positivity) hNinv (hnear z) h ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 := dist_triangle z a (node N l a)
  rw [dist_comm a, node, dist_add_single, norm_circleNode] at h1
  rw [node]
  nlinarith

private lemma summable_atoms {N : ℕ} {s : Set (Cn 1)} {φ : Cn 1 → ℝ} {F : Cn 1 → ℂ}
    {e : s × Fin N → Cn 1 → ℂ} {S B c : ℝ} {z : Cn 1} (hS0 : 0 ≤ S)
    (hFS : ∀ x, ‖F x‖ * Real.exp (-φ x) ≤ S)
    (hebound : ∀ i : s × Fin N, ‖e i z‖ * Real.exp (φ (node N i.2 i.1) - φ z) ≤
      B * Real.exp (-c * dist z (node N i.2 i.1)))
    (hsn : Summable fun i : s × Fin N ↦ Real.exp (-c * dist z (node N i.2 i.1))) :
    Summable fun i ↦ F (node N i.2 i.1) * e i z := by
  refine summable_of_norm_mul_exp_le (t := -φ z) (K := S * B) (c := c)
    (d := fun i : s × Fin N ↦ dist z (node N i.2 i.1)) hsn fun i ↦ ?_
  have h1 : Real.exp (-φ z) =
      Real.exp (-φ (node N i.2 i.1)) * Real.exp (φ (node N i.2 i.1) - φ z) := by
    rw [← Real.exp_add]
    ring_nf
  rw [norm_mul, h1, mul_mul_mul_comm, mul_assoc S]
  exact mul_le_mul (hFS _) (hebound i) (by positivity) hS0

/-- The bound for the projection of one error term. -/
private lemma norm_piece_le {N : ℕ} (hN : N ≠ 0) {D C c G P S : ℝ} {β φ ψ : Cn 1 → ℝ}
    (hβ : IsUnitBump a D β) {H F : Cn 1 → ℂ} (hH : Differentiable ℂ H) (hF : Differentiable ℂ F)
    (hHb : ∀ x, dist x a < 4 → |φ x - (H x).re| ≤ G) (hnear : ∀ x, |ψ x - φ x| ≤ P)
    (hPg : ∀ (g : Cn 1 → ℂ) (a : Cn 1) (A : ℝ), ContDiff ℝ ∞ g → 0 ≤ A →
      tsupport g ⊆ closedBall a 1 → (∀ z, ‖g z‖ ≤ A * Real.exp (ψ z)) →
      (∀ z, ‖conjWirtingerDeriv g z‖ ≤ A * Real.exp (ψ z)) →
      ∀ z, ‖fockProj ψ g z‖ * Real.exp (-ψ z) ≤ C * A * Real.exp (-c * dist z a))
    (hS0 : 0 ≤ S) (hS : ∀ x, dist x a ≤ 3 → ‖F x‖ * Real.exp (-φ x) ≤ S) (z : Cn 1) :
    ‖fockProj ψ (fun w ↦ (β w : ℂ) *
        (F w - ∑ l : Fin N, F (node N l a) * cker N l H a w)) z‖ * Real.exp (-φ z) ≤
      Real.exp P * (C * ((2 + D) * (Real.exp (2 * G + P) * (12 * Real.pi) * S / N)) *
        Real.exp (-c * dist z a)) := by
  have h := hβ.norm_fockProj_le hPg (B := Real.exp (2 * G + P) * (12 * Real.pi) * S / N)
    (by positivity)
    (fun w hw ↦ (contDiffAt_of_differentiable hF w).sub (ContDiffAt.sum fun (l : Fin N) _ ↦
      contDiffAt_const.mul (contDiffAt_cker N l hH (by linarith))))
    (fun w hw ↦ norm_sub_sum_cker_le_weight hN hH hF hHb hnear hS0 hS hw) z
  exact mul_exp_neg_le_of_near (norm_nonneg _) (hnear z) h

/-- The projections of the pieces of an entire function of `BF^∞` add up to it. -/
private lemma hasSum_pieces {m c C P S0 D : ℝ} {φ ψ : Cn 1 → ℝ} (hm : 0 < m) (hc : 0 < c)
    (hψ : ContDiff ℝ ∞ ψ) (hψm : ∀ z v, m * ‖v‖ ^ 2 ≤ levi ψ z v)
    (hnear : ∀ x, |ψ x - φ x| ≤ P)
    (hPg : ∀ (g : Cn 1 → ℂ) (a : Cn 1) (A : ℝ), ContDiff ℝ ∞ g → 0 ≤ A →
      tsupport g ⊆ closedBall a 1 → (∀ z, ‖g z‖ ≤ A * Real.exp (ψ z)) →
      (∀ z, ‖conjWirtingerDeriv g z‖ ≤ A * Real.exp (ψ z)) →
      ∀ z, ‖fockProj ψ g z‖ * Real.exp (-ψ z) ≤ C * A * Real.exp (-c * dist z a))
    (hPF : ∀ (F X : Cn 1 → ℂ) (z : Cn 1) (ρ S D : ℝ), Differentiable ℂ F → ContDiff ℝ ∞ X →
      HasCompactSupport X → 1 ≤ ρ → (∀ w ∈ ball z ρ, X w = 1) →
      (∀ w, ‖conjWirtingerDeriv X w‖ ≤ D) → (∀ w, ‖F w‖ * Real.exp (-ψ w) ≤ S) →
      ‖F z - fockProj ψ (fun w ↦ X w * F w) z‖ * Real.exp (-ψ z) ≤
        C * (S * D) * Real.exp (-c * ρ))
    {s : Set (Cn 1)} {χ : Cn 1 → Cn 1 → ℝ} {Nov : ℕ} (hD : 0 ≤ D)
    (hχ : ∀ a ∈ s, IsUnitBump a D (χ a))
    (hcount : ∀ z (t : Finset (Cn 1)), ↑t ⊆ s → (∀ a ∈ t, dist a z ≤ 2) → t.card ≤ Nov)
    (hone : ∀ z (t : Finset (Cn 1)), ↑t ⊆ s → (∀ a ∈ s, dist a z ≤ 1 → a ∈ t) →
      ∑ a ∈ t, χ a z = 1)
    (hfin : ∀ z R, (s ∩ closedBall z R).Finite) {F : Cn 1 → ℂ} (hF : Differentiable ℂ F)
    (hS0 : 0 ≤ S0) (hFS : ∀ x, ‖F x‖ * Real.exp (-φ x) ≤ S0) {z : Cn 1}
    (hsa : Summable fun a : s ↦ Real.exp (-c * dist z a)) :
    HasSum (fun a : s ↦ fockProj ψ (fun w ↦ (χ a w : ℂ) * F w) z) (F z) := by
  have hFψ (w : Cn 1) : ‖F w‖ * Real.exp (-ψ w) ≤ Real.exp P * S0 := by
    have h1 := abs_le.1 (hnear w)
    calc ‖F w‖ * Real.exp (-ψ w) ≤ ‖F w‖ * (Real.exp P * Real.exp (-φ w)) := by
          rw [← Real.exp_add]
          gcongr
          linarith [h1.1]
      _ = Real.exp P * (‖F w‖ * Real.exp (-φ w)) := by ring
      _ ≤ Real.exp P * S0 := mul_le_mul_of_nonneg_left (hFS w) (Real.exp_pos _).le
  refine hasSum_fockProj hD hχ hcount hone hfin hm hc hψ hψm hPF hF hFψ z ?_
  refine summable_of_norm_mul_exp_le (t := -ψ z) (K := C * ((2 + D) * (Real.exp P * S0))) hsa
    fun a ↦ ?_
  refine (hχ a a.property).norm_fockProj_le hPg (by positivity)
    (fun w _ ↦ contDiffAt_of_differentiable hF w) (fun w _ ↦ ?_) z
  have h1 := mul_le_mul_of_nonneg_right (hFψ w) (Real.exp_pos (ψ w)).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1

/-- The error of the discrete reproducing formula. -/
private lemma ofReal_error_le {N : ℕ} (hN : N ≠ 0) {m M c C G B D : ℝ} {φ ψ : Cn 1 → ℝ}
    (hφ : IsWeight m M φ) (hc : 0 < c) (hψ : ContDiff ℝ ∞ ψ)
    (hψm : ∀ z v, m * ‖v‖ ^ 2 ≤ levi ψ z v) (hnear : ∀ x, |ψ x - φ x| ≤ max M 0) (hC0 : 0 ≤ C)
    {H : Cn 1 → Cn 1 → ℂ} (hH : ∀ a, Differentiable ℂ (H a))
    (hHb : ∀ a x, dist x a < 4 → |φ x - (H a x).re| ≤ G)
    (hPg : ∀ (g : Cn 1 → ℂ) (a : Cn 1) (A : ℝ), ContDiff ℝ ∞ g → 0 ≤ A →
      tsupport g ⊆ closedBall a 1 → (∀ z, ‖g z‖ ≤ A * Real.exp (ψ z)) →
      (∀ z, ‖conjWirtingerDeriv g z‖ ≤ A * Real.exp (ψ z)) →
      ∀ z, ‖fockProj ψ g z‖ * Real.exp (-ψ z) ≤ C * A * Real.exp (-c * dist z a))
    (hPF : ∀ (F X : Cn 1 → ℂ) (z : Cn 1) (ρ S D : ℝ), Differentiable ℂ F → ContDiff ℝ ∞ X →
      HasCompactSupport X → 1 ≤ ρ → (∀ w ∈ ball z ρ, X w = 1) →
      (∀ w, ‖conjWirtingerDeriv X w‖ ≤ D) → (∀ w, ‖F w‖ * Real.exp (-ψ w) ≤ S) →
      ‖F z - fockProj ψ (fun w ↦ X w * F w) z‖ * Real.exp (-ψ z) ≤
        C * (S * D) * Real.exp (-c * ρ))
    {s : Set (Cn 1)} [Countable s] {χ : Cn 1 → Cn 1 → ℝ} {Nov N4 : ℕ} (hD : 0 ≤ D)
    (hχ : ∀ a ∈ s, IsUnitBump a D (χ a))
    (hcount : ∀ z (t : Finset (Cn 1)), ↑t ⊆ s → (∀ a ∈ t, dist a z ≤ 2) → t.card ≤ Nov)
    (hone : ∀ z (t : Finset (Cn 1)), ↑t ⊆ s → (∀ a ∈ s, dist a z ≤ 1 → a ∈ t) →
      ∑ a ∈ t, χ a z = 1)
    (hfin : ∀ z R, (s ∩ closedBall z R).Finite)
    (hN4 : ∀ z (t : Finset (Cn 1)), ↑t ⊆ s → (∀ a ∈ t, dist a z ≤ 4) → t.card ≤ N4)
    {Cs : ℝ≥0} (hCs : ∀ F : Cn 1 → ℂ, Differentiable ℂ F → ∀ a : Cn 1, ∃ S : ℝ, 0 ≤ S ∧
      ENNReal.ofReal S ≤ Cs * ∫⁻ x in ball a 4, ENNReal.ofReal (‖F x‖ * Real.exp (-φ x)) ∧
      ∀ x, dist x a ≤ 3 → ‖F x‖ * Real.exp (-φ x) ≤ S)
    {e : s × Fin N → Cn 1 → ℂ} (he : ∀ i, e i = fockProj ψ
      fun w ↦ (χ i.1 w : ℂ) * cker N i.2 (H i.1) i.1 w)
    (hebound : ∀ (i : s × Fin N) z, ‖e i z‖ * Real.exp (φ (node N i.2 i.1) - φ z) ≤
      B * Real.exp (-c * dist z (node N i.2 i.1)))
    {z : Cn 1} (hsa : Summable fun a : s ↦ Real.exp (-c * dist z a))
    (hsn : Summable fun i : s × Fin N ↦ Real.exp (-c * dist z (node N i.2 i.1)))
    {F : Cn 1 → ℂ} (hF : MemFock φ ∞ F) :
    ENNReal.ofReal (‖F z - ∑' i, F (node N i.2 i.1) * e i z‖ * Real.exp (-φ z)) ≤
      ENNReal.ofReal (Real.exp (max M 0) * C *
          ((2 + D) * (Real.exp (2 * G + max M 0) * (12 * Real.pi))) / N) * Cs *
        (ENNReal.ofReal (Real.exp (c * 4)) * (N4 *
          ∫⁻ x, ENNReal.ofReal (Real.exp (-c * dist z x) * (‖F x‖ * Real.exp (-φ x))))) := by
  set P := max M 0
  set E := Real.exp (2 * G + P)
  set K3 := Real.exp P * C * ((2 + D) * (E * (12 * Real.pi))) with hK3
  obtain ⟨S0, hS0, hFS⟩ := exists_bound_of_memFock hF
  have hFsum := hasSum_pieces hφ.pos hc hψ hψm hnear hPg hPF hD hχ hcount hone hfin hF.1
    hS0 hFS hsa
  have hsi := summable_atoms (N := N) hS0 hFS (hebound · z) hsn
  choose S hS0' hSI hSb using fun a ↦ hCs F hF.1 a
  set d : s → ℂ := fun a ↦ fockProj ψ (fun w ↦ (χ a w : ℂ) *
    (F w - ∑ l : Fin N, F (node N l a) * cker N l (H a) a w)) z
  have hdsum : HasSum d (F z - ∑' i, F (node N i.2 i.1) * e i z) := by
    have h2 := hsi.hasSum.prod_fiberwise fun a ↦
      hasSum_fintype fun l : Fin N ↦ F (node N l a) * e (a, l) z
    refine (hFsum.sub h2).congr_fun fun a ↦ ?_
    simp only [he]
    exact eq_sub_of_add_eq (fockProj_eq_add_sum (hχ a a.property) (hH _) hF.1 hφ.pos hψ hψm z).symm
  have hdb (a : s) : ‖d a‖ * Real.exp (-φ z) ≤ K3 / N * S a * Real.exp (-c * dist z a) :=
    (norm_piece_le hN (hχ a a.property) (hH _) hF.1 (hHb a) hnear hPg (hS0' a) (hSb a)
      z).trans_eq (by rw [hK3]; ring)
  refine (ofReal_norm_mul_le_tsum hdsum (Real.exp_pos _).le hdb).trans ?_
  have hfc : Continuous fun x ↦ ‖F x‖ * Real.exp (-φ x) :=
    hF.1.continuous.norm.mul hφ.continuous.neg.rexp
  exact tsum_le_of_local (s := s) (S := fun a : s ↦ S a) (Cs := Cs) (c := c) (z := z)
    (by positivity) (fun a : s ↦ hSI a) (tsum_exp_mul_setLIntegral_le hN4 hc.le hfc z)

/-- The discrete reproducing formula in `ℂ`. The rate `c` does not depend on the precision `η`. The
error is bounded by an integral with an exponential kernel. -/
theorem exists_reproducing {m M : ℝ} {φ : Cn 1 → ℝ} (hφ : IsWeight m M φ) :
    ∃ c > 0, ∀ η > 0, ∃ (ι : Type) (_ : Countable ι) (ζ : ι → Cn 1) (e : ι → Cn 1 → ℂ) (B : ℝ≥0),
      (∀ i, Differentiable ℂ (e i)) ∧
      (∀ i z, ‖e i z‖ * Real.exp (φ (ζ i) - φ z) ≤ B * Real.exp (-c * dist z (ζ i))) ∧
      (∀ z, ∑' i, ENNReal.ofReal (Real.exp (-c * dist z (ζ i))) ≤ B) ∧
      ∀ F : Cn 1 → ℂ, MemFock φ ∞ F → ∀ z,
        ENNReal.ofReal (‖F z - ∑' i, F (ζ i) * e i z‖ * Real.exp (-φ z)) ≤
          ENNReal.ofReal η * ∫⁻ x, ENNReal.ofReal
            (Real.exp (-c * dist z x) * (‖F x‖ * Real.exp (-φ x))) := by
  obtain ⟨c, hc, C, hC0, HP⟩ := exists_fockProj_bounds 1 hφ.pos (le_max_right M 0)
  obtain ⟨ψ, hψ, hlevi, hnear⟩ := hφ.exists_smooth_uniformly_near
  have hlevi' (x v : Cn 1) : levi ψ x v ∈ Icc (m * ‖v‖ ^ 2) (max M 0 * ‖v‖ ^ 2) :=
    ⟨(hlevi x v).1, (hlevi x v).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  have hψm (x v : Cn 1) := (hlevi' x v).1
  obtain ⟨hPg, hPF⟩ := HP ψ hψ hlevi'
  obtain ⟨G, _, _, hgauge⟩ := exists_weight_gauge 1 m M
  choose H hHd hHb _ using fun a ↦ hgauge φ hφ a
  obtain ⟨s, χ, Nov, D, hD, hs, _, hχ, hcount, hone⟩ := exists_net
  have hfin (z : Cn 1) (R : ℝ) : (s ∩ closedBall z R).Finite :=
    finite_inter_closedBall (δ := 1 / 4) (by norm_num) hs z R
  obtain ⟨N4, hN4⟩ := exists_card_le 1 (δ := 1 / 4) (by norm_num) 4
  obtain ⟨Ke, hKe0, hKe⟩ := exists_tsum_exp_le (δ := 1 / 4) (by norm_num) hc
  obtain ⟨Cs, hCs⟩ := exists_sup_le_setIntegral hφ
  set E := Real.exp (2 * G 4 + max M 0)
  set K3 := Real.exp (max M 0) * C * ((2 + D) * (E * (12 * Real.pi)))
  set K4 := K3 * Cs * Real.exp (c * 4) * N4
  refine ⟨c, hc, fun η hη ↦ ?_⟩
  obtain ⟨N, hNη⟩ := exists_nat_gt (K4 / η)
  have hK40 : 0 ≤ K4 := by positivity
  have hN0 : 0 < (N : ℝ) := lt_of_le_of_lt (div_nonneg hK40 hη.le) hNη
  have hN : N ≠ 0 := by exact_mod_cast hN0.ne'
  set B1 := Real.exp (max M 0) * C * ((2 + D) * (2 * E)) * Real.exp (c * 2) with hB1
  set B := B1 + N * Real.exp (c * 2) * Ke with hB
  have hB0 : 0 ≤ B := by positivity
  set ζ : s × Fin N → Cn 1 := fun i ↦ node N i.2 i.1 with hζ
  set e : s × Fin N → Cn 1 → ℂ := fun i ↦
    fockProj ψ fun w ↦ (χ i.1 w : ℂ) * cker N i.2 (H i.1) i.1 w with he
  have hediff (i : s × Fin N) : Differentiable ℂ (e i) := by
    have hb := hχ i.1 i.1.property
    refine differentiable_fockProj hφ.pos hψ hψm
      (hb.contDiff_mul fun w hw ↦ contDiffAt_cker N i.2 (hHd _) (by linarith)) ?_
    exact (isCompact_closedBall _ 1).of_isClosed_subset (isClosed_tsupport _) (hb.tsupport_mul _)
  have hebound (i : s × Fin N) (z : Cn 1) :
      ‖e i z‖ * Real.exp (φ (ζ i) - φ z) ≤ B * Real.exp (-c * dist z (ζ i)) :=
    (norm_atom_le hN (hχ i.1 i.1.property) hC0 hc.le (hHd _) (fun x hx ↦ hHb i.1 4 x hx) hnear
      hPg i.2 z).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (Real.exp_pos _).le)
  have htsum (z : Cn 1) : ∑' i, ENNReal.ofReal (Real.exp (-c * dist z (ζ i))) ≤
      ENNReal.ofReal B :=
    (tsum_node_le (N := N) hc.le (z := z) (hKe s hs inferInstance z)).trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity)))
  refine ⟨s × Fin N, inferInstance, ζ, e, B.toNNReal, hediff,
    by simpa only [Real.coe_toNNReal B hB0] using hebound, htsum, fun F hF z ↦ ?_⟩
  refine (ofReal_error_le hN hφ hc hψ hψm hnear hC0 hHd (fun a x hx ↦ hHb a 4 x hx) hPg hPF hD hχ
    hcount hone hfin (hN4 s hs) hCs (e := e) (fun _ ↦ rfl) hebound
    (summable_of_tsum_ofReal_le (fun _ ↦ (Real.exp_pos _).le) (hKe s hs inferInstance z))
    (summable_of_tsum_ofReal_le (fun _ ↦ (Real.exp_pos _).le) (htsum z)) hF).trans ?_
  refine ofReal_const_le (by positivity) (by positivity) ?_
  rw [div_lt_iff₀ hη] at hNη
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hN0]
  linarith

end FH
