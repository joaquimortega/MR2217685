/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Twisted
public import FockHypersurfaces.Interpolation
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The projection given by the canonical solution of the `∂̄`-equation

For a smooth weight `ψ` whose Levi form is bounded below, and a test function `g`, let `u` be the
canonical solution of `∂̄u = ∂̄g` in `L²(e^{-2ψ})`. The entire function `g - u` is `fockProj ψ g`.
It is linear in `g`, it is concentrated near the support of `g`, and it recovers an entire function
`F` of bounded growth from `X F`, where `X` is a large cut-off.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace FH

open TauCeti

variable {n : ℕ}

/-- The `∂̄`-derivative of the product of a function and a holomorphic one. -/
theorem conjWirtingerDeriv_mul_of_differentiableAt {X F : Cn n → ℂ} {z : Cn n}
    (hX : DifferentiableAt ℝ X z) (hF : DifferentiableAt ℂ F z) :
    conjWirtingerDeriv (fun w ↦ X w * F w) z = F z • conjWirtingerDeriv X z := by
  ext v
  rw [_root_.smul_apply, conjWirtingerDeriv_apply, conjWirtingerDeriv_apply,
    fderiv_fun_mul hX (hF.restrictScalars ℝ)]
  simp only [_root_.add_apply, _root_.smul_apply, hF.fderiv_restrictScalars ℝ,
    ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  linear_combination (2⁻¹ * X z * fderiv ℂ F z v) * I_mul_I

/-- `u` is the canonical solution of `∂̄u = ∂̄g` in `L²(e^{-2ψ})`. -/
private structure IsCanSol (ψ : Cn n → ℝ) (g u : Cn n → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ u
  dbar : ∀ z, conjWirtingerDeriv u z = conjWirtingerDeriv g z
  int : Integrable fun z ↦ ‖u z‖ ^ 2 * Real.exp (-(2 * ψ z))
  orth : ∀ h : Cn n → ℂ, Differentiable ℂ h →
    Integrable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-(2 * ψ z))) →
    ∫ z, u z * conj (h z) * (Real.exp (-(2 * ψ z)) : ℂ) = 0

open scoped Classical in
/-- The projection `g - u`, where `u` is the canonical solution of `∂̄u = ∂̄g` in `L²(e^{-2ψ})`. -/
noncomputable def fockProj (ψ : Cn n → ℝ) (g : Cn n → ℂ) : Cn n → ℂ :=
  if h : ∃ u, IsCanSol ψ g u then fun z ↦ g z - h.choose z else 0

private lemma IsCanSol.fockProj_eq {ψ : Cn n → ℝ} (hψ : Continuous ψ) {g u : Cn n → ℂ}
    (h : IsCanSol ψ g u) : fockProj ψ g = fun z ↦ g z - u z := by
  have hex : ∃ u, IsCanSol ψ g u := ⟨u, h⟩
  have h' := hex.choose_spec
  have : hex.choose = u :=
    canonical_solution_unique (φ := fun z ↦ 2 * ψ z) (continuous_const.mul hψ) h'.smooth
      h.smooth (fun z ↦ (h'.dbar z).trans (h.dbar z).symm) h'.int h.int h'.orth h.orth
  rw [fockProj, dite_eq_left hex, this]

private lemma two_mul_le_levi_two_mul {ψ : Cn n → ℝ} {m : ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψm : ∀ z v, m * ‖v‖ ^ 2 ≤ levi ψ z v) (z v : Cn n) :
    2 * m * ‖v‖ ^ 2 ≤ levi (fun z ↦ 2 * ψ z) z v := by
  rw [levi_const_mul 2 (contDiff_infty.1 hψ 2).contDiffAt, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hψm z v) zero_le_two

private lemma integrable_sq_dbar {ψ : Cn n → ℝ} (hψ : Continuous ψ) {g : Cn n → ℂ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable fun z ↦ ‖conjWirtingerDeriv g z‖ ^ 2 * Real.exp (-(2 * ψ z)) := by
  have hcont : Continuous (conjWirtingerDeriv g) := (isClosedForm_dbar hg).contDiff.continuous
  refine ((hcont.norm.pow 2).mul
    (continuous_const.mul hψ).neg.rexp).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (hc.fderiv ℝ) fun z hz ↦ ?_
  have h0 : conjWirtingerDeriv g z = 0 := by
    ext v
    simp [conjWirtingerDeriv_apply, image_eq_zero_of_notMem_tsupport hz]
  simp [h0]

private lemma integrable_sq_test {ψ : Cn n → ℝ} (hψ : Continuous ψ) {g : Cn n → ℂ}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-(2 * ψ z)) :=
  ((hg.norm.pow 2).mul (continuous_const.mul hψ).neg.rexp).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hc fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz])

/-- The localised estimate for the canonical solution of `∂̄u = ∂̄g`. -/
private lemma exists_isCanSol (n : ℕ) {m : ℝ} (hm : 0 < m) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ ψ : Cn n → ℝ, ContDiff ℝ ∞ ψ →
      (∀ z v, m * ‖v‖ ^ 2 ≤ levi ψ z v) → ∀ g : Cn n → ℂ, ContDiff ℝ ∞ g →
      HasCompactSupport g → ∃ u, IsCanSol ψ g u ∧
        ∀ z₀, ∫ z, ‖u z‖ ^ 2 * Real.exp (-(2 * ψ z)) * Real.exp (-κ * √(1 + ‖z - z₀‖ ^ 2)) ≤
          C * ∫ z, ‖conjWirtingerDeriv g z‖ ^ 2 * Real.exp (-(2 * ψ z)) *
            Real.exp (-κ * √(1 + ‖z - z₀‖ ^ 2)) := by
  obtain ⟨κ, C, hκ, hC, H⟩ := exists_canonical_localized_solution n (c := 2 * m) (by positivity)
  refine ⟨κ, C, hκ, hC, fun ψ hψ hψm g hg hc ↦ ?_⟩
  obtain ⟨u, hu, hdu, hui, horth, hloc⟩ := H (fun z ↦ 2 * ψ z) (contDiff_const.mul hψ)
    (two_mul_le_levi_two_mul hψ hψm) _ (isClosedForm_dbar hg)
    (integrable_sq_dbar hψ.continuous hg hc)
  exact ⟨u, ⟨hu, hdu, hui, horth⟩, hloc⟩

variable {ψ : Cn n → ℝ} {m : ℝ}

private lemma exists_isCanSol' (hm : 0 < m) (hψ : ContDiff ℝ ∞ ψ)
    (hψm : ∀ z v, m * ‖v‖ ^ 2 ≤ levi ψ z v) {g : Cn n → ℂ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) : ∃ u, IsCanSol ψ g u := by
  obtain ⟨_, _, _, _, H⟩ := exists_isCanSol n hm
  obtain ⟨u, hu, _⟩ := H ψ hψ hψm g hg hc
  exact ⟨u, hu⟩

/-- The projection of a test function is entire. -/
theorem differentiable_fockProj (hm : 0 < m) (hψ : ContDiff ℝ ∞ ψ)
    (hψm : ∀ z v, m * ‖v‖ ^ 2 ≤ levi ψ z v) {g : Cn n → ℂ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) : Differentiable ℂ (fockProj ψ g) := by
  obtain ⟨u, hu⟩ := exists_isCanSol' hm hψ hψm hg hc
  rw [hu.fockProj_eq hψ.continuous]
  exact differentiable_sub_of_conjWirtingerDeriv_eq (hg.differentiable (by simp))
    (hu.smooth.differentiable (by simp)) fun z ↦ (hu.dbar z).symm

private lemma isCanSol_zero : IsCanSol ψ 0 0 :=
  ⟨contDiff_const, fun _ ↦ rfl, by simp, fun _ _ _ ↦ by simp⟩

private lemma IsCanSol.add (hψ : Continuous ψ) {g₁ g₂ u₁ u₂ : Cn n → ℂ}
    (h₁ : IsCanSol ψ g₁ u₁) (h₂ : IsCanSol ψ g₂ u₂) (hg₁ : Differentiable ℝ g₁)
    (hg₂ : Differentiable ℝ g₂) : IsCanSol ψ (g₁ + g₂) (u₁ + u₂) := by
  have hψ2 : Continuous fun z ↦ 2 * ψ z := continuous_const.mul hψ
  have hint : Integrable fun z ↦ ‖(u₁ + u₂) z‖ ^ 2 * Real.exp (-(2 * ψ z)) := by
    have := integrable_sq_sub (ψ := fun z ↦ 2 * ψ z) (V := fun z ↦ -u₂ z) hψ2
      h₁.smooth.continuous h₂.smooth.continuous.neg h₁.int (by simpa using h₂.int)
    simpa using this
  refine ⟨h₁.smooth.add h₂.smooth, fun z ↦ ?_, hint, fun h hh hhi ↦ ?_⟩
  · rw [conjWirtingerDeriv_add (h₁.smooth.differentiable (by simp) z)
      (h₂.smooth.differentiable (by simp) z), conjWirtingerDeriv_add (hg₁ z) (hg₂ z),
      h₁.dbar, h₂.dbar]
  · have i₁ := integrable_mul_conj (ψ := fun z ↦ 2 * ψ z) hψ2 h₁.smooth.continuous
      hh.continuous h₁.int hhi
    have i₂ := integrable_mul_conj (ψ := fun z ↦ 2 * ψ z) hψ2 h₂.smooth.continuous
      hh.continuous h₂.int hhi
    simp only [Pi.add_apply, add_mul]
    rw [integral_add i₁ i₂, h₁.orth h hh hhi, h₂.orth h hh hhi, add_zero]

private lemma IsCanSol.const_mul {g u : Cn n → ℂ} (h : IsCanSol ψ g u)
    (hg : Differentiable ℝ g) (k : ℂ) :
    IsCanSol ψ (fun z ↦ k * g z) (fun z ↦ k * u z) := by
  refine ⟨contDiff_const.mul h.smooth, fun z ↦ ?_, ?_, fun f hf hfi ↦ ?_⟩
  · have hu := h.smooth.differentiable (by simp) z
    ext v
    have hd := congrArg (fun L ↦ L v) (h.dbar z)
    simp only [conjWirtingerDeriv_apply, smul_eq_mul] at hd ⊢
    rw [fderiv_const_mul hu, fderiv_const_mul (hg z)]
    simp only [_root_.smul_apply, smul_eq_mul]
    linear_combination k * hd
  · refine (h.int.const_mul (‖k‖ ^ 2)).congr (.of_forall fun z ↦ ?_)
    simp only [norm_mul]
    ring
  · simp only [mul_assoc k]
    rw [integral_const_mul, h.orth f hf hfi, mul_zero]

/-- The projection commutes with finite linear combinations of test functions. -/
theorem fockProj_sum {ι : Type*} (hm : 0 < m) (hψ : ContDiff ℝ ∞ ψ)
    (hψm : ∀ z v, m * ‖v‖ ^ 2 ≤ levi ψ z v) (t : Finset ι) (k : ι → ℂ) (g : ι → Cn n → ℂ)
    (hg : ∀ i ∈ t, ContDiff ℝ ∞ (g i)) (hc : ∀ i ∈ t, HasCompactSupport (g i)) (z : Cn n) :
    fockProj ψ (fun z ↦ ∑ i ∈ t, k i * g i z) z = ∑ i ∈ t, k i * fockProj ψ (g i) z := by
  classical
  choose! u hu using fun i (hi : i ∈ t) ↦ exists_isCanSol' hm hψ hψm (hg i hi) (hc i hi)
  have key : ∀ s ⊆ t, IsCanSol ψ (fun z ↦ ∑ i ∈ s, k i * g i z)
      (fun z ↦ ∑ i ∈ s, k i * u i z) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ ↦ by simpa [Pi.zero_def] using isCanSol_zero (ψ := ψ)
    | insert a s ha ih =>
      intro hs
      rw [Finset.insert_subset_iff] at hs
      have hd : ∀ i ∈ t, Differentiable ℝ (g i) := fun i hi ↦ (hg i hi).differentiable (by simp)
      have h1 := ((hu a hs.1).const_mul (hd a hs.1) (k a)).add hψ.continuous (ih hs.2)
        ((hd a hs.1).const_mul (k a))
        (Differentiable.fun_sum fun i hi ↦ (hd i (hs.2 hi)).const_mul (k i))
      simpa only [Finset.sum_insert ha, Pi.add_def] using h1
  rw [(key t subset_rfl).fockProj_eq hψ.continuous]
  simp only
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(hu i hi).fockProj_eq hψ.continuous, mul_sub]

/-- The sub-mean value property of `|h|² e^{-2ψ}` for entire `h`. -/
private lemma exists_sq_le_setIntegral (n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Cn n → ℝ, ContDiff ℝ ∞ ψ → (∀ z v, levi ψ z v ≤ M * ‖v‖ ^ 2) →
      ∀ h : Cn n → ℂ, Differentiable ℂ h → ∀ z₀,
        (‖h z₀‖ * Real.exp (-ψ z₀)) ^ 2 ≤
          C * ∫ z in ball z₀ 1, ‖h z‖ ^ 2 * Real.exp (-(2 * ψ z)) := by
  obtain ⟨k, hk⟩ := exists_isCutoff n (r₁ := 1 / 2) (r₂ := 1) (by norm_num) (by norm_num)
  have hK : 0 < ∫ ζ, k ζ := hk.integral_pos (by norm_num)
  refine ⟨(∫ ζ, k ζ)⁻¹ * Real.exp (2 * M), by positivity, fun ψ hψ hψM h hh z₀ ↦ ?_⟩
  have key := sq_weighted_mul_integral_le hk hh (contDiff_infty.1 hψ 2) hM hψM z₀
  have he : (fun z ↦ (‖h z‖ * Real.exp (-ψ z)) ^ 2) =
      fun z ↦ ‖h z‖ ^ 2 * Real.exp (-(2 * ψ z)) := by
    funext z
    rw [mul_pow, ← Real.exp_natCast_mul]
    norm_num
  rw [he] at key
  rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ hK]
  exact key

private lemma setIntegral_ball_le {κ : ℝ} (hκ : 0 < κ) {u : Cn n → ℂ} (hψ : Continuous ψ)
    (hu : Continuous u) (hui : Integrable fun z ↦ ‖u z‖ ^ 2 * Real.exp (-(2 * ψ z)))
    (z₀ : Cn n) :
    ∫ z in ball z₀ 1, ‖u z‖ ^ 2 * Real.exp (-(2 * ψ z)) ≤
      Real.exp (2 * κ) * ∫ z, ‖u z‖ ^ 2 * Real.exp (-(2 * ψ z)) *
        Real.exp (-κ * √(1 + ‖z - z₀‖ ^ 2)) := by
  have hwi : Integrable fun z ↦ ‖u z‖ ^ 2 * Real.exp (-(2 * ψ z)) *
      Real.exp (-κ * √(1 + ‖z - z₀‖ ^ 2)) := by
    have hcont : Continuous fun z ↦ ‖u z‖ ^ 2 * Real.exp (-(2 * ψ z)) *
        Real.exp (-κ * √(1 + ‖z - z₀‖ ^ 2)) := by fun_prop
    refine hui.mono' hcont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    rw [neg_mul, neg_nonpos]
    positivity
  rw [← integral_const_mul, ← integral_indicator measurableSet_ball]
  refine integral_mono (hui.indicator measurableSet_ball) (hwi.const_mul _) fun z ↦ ?_
  refine indicator_apply_le' (fun hz ↦ ?_) fun _ ↦ by positivity
  rw [mem_ball, dist_eq_norm] at hz
  have hs : √(1 + ‖z - z₀‖ ^ 2) ≤ 2 :=
    Real.sqrt_le_iff.2 ⟨zero_le_two, by nlinarith [norm_nonneg (z - z₀)]⟩
  rw [mul_left_comm, ← Real.exp_add]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by nlinarith))

private lemma sq_mul_exp_le_sq {b A p : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ A * Real.exp p) :
    b ^ 2 * Real.exp (-(2 * p)) ≤ A ^ 2 := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0 hb 2) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
  norm_num

/-- The integral of a nonnegative function supported in a closed unit ball. -/
private lemma integral_le_of_closedBall {w : Cn n → ℝ} (hw0 : ∀ z, 0 ≤ w z) (a : Cn n) {B : ℝ}
    (hw : ∀ z ∈ closedBall a 1, w z ≤ B) (hwo : ∀ z ∉ closedBall a 1, w z = 0) :
    ∫ z, w z ≤ volume.real (closedBall (0 : Cn n) 1) * B := by
  have hball : volume.real (closedBall a 1) = volume.real (closedBall (0 : Cn n) 1) := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_closedBall_center]
  have hBi : Integrable ((closedBall a 1).indicator fun _ ↦ B) :=
    (integrableOn_const (isCompact_closedBall a 1).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  refine (integral_mono_of_nonneg (.of_forall hw0) hBi (.of_forall fun z ↦ ?_)).trans_eq ?_
  · by_cases hz : z ∈ closedBall a 1
    · rw [indicator_of_mem hz]
      exact hw z hz
    · rw [indicator_of_notMem hz, hwo z hz]
  · rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, hball]

private lemma eq_zero_of_tsupport_subset {g : Cn n → ℂ} {a : Cn n}
    (hsupp : tsupport g ⊆ closedBall a 1) {z : Cn n} (hz : z ∉ closedBall a 1) :
    g z = 0 ∧ conjWirtingerDeriv g z = 0 := by
  have h0 : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hsupp h)
  refine ⟨h0.self_of_nhds, ?_⟩
  ext v
  simp [conjWirtingerDeriv_apply, h0.fderiv_eq]

/-- The weighted norm of `∂̄g` seen from `z₀`, for `g` supported in the unit ball around `a`. -/
private lemma integral_dbar_weight_le {κ A : ℝ} (hκ : 0 < κ) {ψ : Cn n → ℝ} {g : Cn n → ℂ}
    {a : Cn n} (hsupp : tsupport g ⊆ closedBall a 1)
    (hdA : ∀ z, ‖conjWirtingerDeriv g z‖ ≤ A * Real.exp (ψ z)) (z₀ : Cn n) :
    ∫ z, ‖conjWirtingerDeriv g z‖ ^ 2 * Real.exp (-(2 * ψ z)) *
        Real.exp (-κ * √(1 + ‖z - z₀‖ ^ 2)) ≤
      volume.real (closedBall (0 : Cn n) 1) *
        (A ^ 2 * (Real.exp κ * Real.exp (-κ * dist z₀ a))) := by
  refine integral_le_of_closedBall (fun z ↦ by positivity) a (fun z hz ↦ ?_)
    fun z hz ↦ by simp [(eq_zero_of_tsupport_subset hsupp hz).2]
  refine mul_le_mul (sq_mul_exp_le_sq (norm_nonneg _) (hdA z)) ?_ (Real.exp_pos _).le
    (by positivity)
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : ‖z - z₀‖ ≤ √(1 + ‖z - z₀‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 := dist_triangle z₀ z a
  rw [dist_comm z₀ z, dist_eq_norm z z₀] at h2
  rw [mem_closedBall] at hz
  nlinarith

/-- The weighted norm of `g` near `z₀`, for `g` supported in the unit ball around `a`. -/
private lemma setIntegral_sq_test_le {κ A : ℝ} (hκ : 0 < κ) {ψ : Cn n → ℝ} (hψ : Continuous ψ)
    {g : Cn n → ℂ} (hg : Continuous g) {a : Cn n} (hsupp : tsupport g ⊆ closedBall a 1)
    (hgA : ∀ z, ‖g z‖ ≤ A * Real.exp (ψ z)) (z₀ : Cn n) :
    ∫ z in ball z₀ 1, ‖g z‖ ^ 2 * Real.exp (-(2 * ψ z)) ≤
      volume.real (closedBall (0 : Cn n) 1) *
        (A ^ 2 * (Real.exp (2 * κ) * Real.exp (-κ * dist z₀ a))) := by
  have hc : HasCompactSupport g :=
    (isCompact_closedBall a 1).of_isClosed_subset (isClosed_tsupport _) hsupp
  by_cases hd : dist z₀ a ≤ 2
  · refine (setIntegral_le_integral (integrable_sq_test hψ hg hc)
      (.of_forall fun z ↦ by positivity)).trans ?_
    refine integral_le_of_closedBall (fun z ↦ by positivity) a (fun z _ ↦ ?_)
      fun z hz ↦ by simp [(eq_zero_of_tsupport_subset hsupp hz).1]
    refine (sq_mul_exp_le_sq (norm_nonneg _) (hgA z)).trans
      (le_mul_of_one_le_right (by positivity) ?_)
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  rw [setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_]
  · positivity
  have : z ∉ closedBall a 1 := fun h ↦ hd <| by
    rw [mem_closedBall] at h
    rw [mem_ball'] at hz
    linarith [dist_triangle z₀ z a]
  simp [(eq_zero_of_tsupport_subset hsupp this).1]

private lemma setIntegral_sq_sub_le {ψ : Cn n → ℝ} {g u p : Cn n → ℂ}
    (hpu : ∀ z, p z = g z - u z)
    (hg : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-(2 * ψ z)))
    (hu : Integrable fun z ↦ ‖u z‖ ^ 2 * Real.exp (-(2 * ψ z))) (z₀ : Cn n) :
    ∫ z in ball z₀ 1, ‖p z‖ ^ 2 * Real.exp (-(2 * ψ z)) ≤
      2 * (∫ z in ball z₀ 1, ‖g z‖ ^ 2 * Real.exp (-(2 * ψ z))) +
      2 * ∫ z in ball z₀ 1, ‖u z‖ ^ 2 * Real.exp (-(2 * ψ z)) := by
  have i₁ := hg.integrableOn (s := ball z₀ 1)
  have i₂ := hu.integrableOn (s := ball z₀ 1)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (i₁.const_mul _) (i₂.const_mul _)]
  refine integral_mono_of_nonneg (.of_forall fun z ↦ by positivity)
    ((i₁.const_mul _).add (i₂.const_mul _)) (.of_forall fun z ↦ ?_)
  have h1 : ‖p z‖ ^ 2 ≤ 2 * ‖g z‖ ^ 2 + 2 * ‖u z‖ ^ 2 := by
    rw [hpu]
    nlinarith [norm_sub_le (g z) (u z), norm_nonneg (g z - u z), sq_nonneg (‖g z‖ - ‖u z‖)]
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq ?_
  ring

/-- The bound for the projection of a function supported in a unit ball. -/
private lemma exists_norm_fockProj_le (n : ℕ) {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M) :
    ∃ c > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Cn n → ℝ, ContDiff ℝ ∞ ψ →
      (∀ z v, levi ψ z v ∈ Icc (m * ‖v‖ ^ 2) (M * ‖v‖ ^ 2)) →
      ∀ (g : Cn n → ℂ) (a : Cn n) (A : ℝ), ContDiff ℝ ∞ g → 0 ≤ A →
      tsupport g ⊆ closedBall a 1 → (∀ z, ‖g z‖ ≤ A * Real.exp (ψ z)) →
      (∀ z, ‖conjWirtingerDeriv g z‖ ≤ A * Real.exp (ψ z)) →
      ∀ z, ‖fockProj ψ g z‖ * Real.exp (-ψ z) ≤ C * A * Real.exp (-c * dist z a) := by
  obtain ⟨κ, C₁, hκ, hC₁, H⟩ := exists_isCanSol n hm
  obtain ⟨C₀, hC₀, H₀⟩ := exists_sq_le_setIntegral n hM
  set V := volume.real (closedBall (0 : Cn n) 1)
  set K := C₀ * (2 * (V * Real.exp (2 * κ)) + 2 * (Real.exp (2 * κ) * (C₁ * (V * Real.exp κ))))
    with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨κ / 2, by positivity, √K, Real.sqrt_nonneg _,
    fun ψ hψ hlevi g a A hg hA hsupp hgA hdA z₀ ↦ ?_⟩
  have hc : HasCompactSupport g :=
    (isCompact_closedBall a 1).of_isClosed_subset (isClosed_tsupport _) hsupp
  obtain ⟨u, hu, hloc⟩ := H ψ hψ (fun z v ↦ (hlevi z v).1) g hg hc
  set p := fockProj ψ g with hp
  have hpd : Differentiable ℂ p :=
    differentiable_fockProj hm hψ (fun z v ↦ (hlevi z v).1) hg hc
  have hpu (z) : p z = g z - u z := by rw [hp, hu.fockProj_eq hψ.continuous]
  have hJ := integral_dbar_weight_le hκ hsupp hdA z₀
  have hG := setIntegral_sq_test_le hκ hψ.continuous hg.continuous hsupp hgA z₀
  have hpi := setIntegral_sq_sub_le hpu
    (integrable_sq_test hψ.continuous hg.continuous hc) hu.int z₀
  have hU := (setIntegral_ball_le hκ hψ.continuous hu.smooth.continuous hu.int z₀).trans
    (mul_le_mul_of_nonneg_left ((hloc z₀).trans (mul_le_mul_of_nonneg_left hJ hC₁.le))
      (Real.exp_pos _).le)
  have hsq : (‖p z₀‖ * Real.exp (-ψ z₀)) ^ 2 ≤ K * (A * Real.exp (-(κ / 2) * dist z₀ a)) ^ 2 := by
    refine (H₀ ψ hψ (fun z v ↦ (hlevi z v).2) p hpd z₀).trans ?_
    refine (mul_le_mul_of_nonneg_left (hpi.trans (add_le_add
      (mul_le_mul_of_nonneg_left hG zero_le_two) (mul_le_mul_of_nonneg_left hU zero_le_two)))
      hC₀).trans_eq ?_
    have he : Real.exp (-(κ / 2) * dist z₀ a) ^ 2 = Real.exp (-κ * dist z₀ a) := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    rw [mul_pow A, he, hK]
    ring
  have h2 := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul hK0, Real.sqrt_sq (by positivity)] at h2
  exact h2.trans_eq (by ring)

/-- The weighted norm of `∂̄(X F)` seen from `z₀`, when `X = 1` on a large ball around `z₀`. -/
private lemma integral_cutoff_weight_le {κ ρ S D : ℝ} (hκ : 0 < κ) {ψ : Cn n → ℝ}
    {F X : Cn n → ℂ} {z₀ : Cn n} (hF : Differentiable ℂ F) (hX : Differentiable ℝ X)
    (hS : 0 ≤ S) (hX1 : ∀ w ∈ ball z₀ ρ, X w = 1)
    (hXD : ∀ w, ‖conjWirtingerDeriv X w‖ ≤ D) (hFS : ∀ w, ‖F w‖ * Real.exp (-ψ w) ≤ S) :
    ∫ w, ‖conjWirtingerDeriv (fun w ↦ X w * F w) w‖ ^ 2 * Real.exp (-(2 * ψ w)) *
        Real.exp (-κ * √(1 + ‖w - z₀‖ ^ 2)) ≤
      (S * D) ^ 2 * Real.exp (-(κ / 2) * ρ) * ∫ x : Cn n, Real.exp (-(κ / 2) * ‖x‖) := by
  have hdbar (w : Cn n) : conjWirtingerDeriv (fun w ↦ X w * F w) w =
      F w • conjWirtingerDeriv X w :=
    conjWirtingerDeriv_mul_of_differentiableAt (hX w) (hF w)
  have hJi : Integrable fun w : Cn n ↦ Real.exp (-(κ / 2) * ‖w - z₀‖) :=
    (integrable_exp_neg_mul_norm (half_pos hκ)).comp_sub_right z₀
  rw [← integral_sub_right_eq_self (fun x ↦ Real.exp (-(κ / 2) * ‖x‖)) z₀, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun w ↦ by positivity) (hJi.const_mul _)
    (.of_forall fun w ↦ ?_)
  by_cases hw : w ∈ ball z₀ ρ
  · have h0 : conjWirtingerDeriv X w = 0 := by
      have : X =ᶠ[𝓝 w] fun _ ↦ 1 := by
        filter_upwards [isOpen_ball.mem_nhds hw] with y hy using hX1 y hy
      ext v
      simp [conjWirtingerDeriv_apply, this.fderiv_eq]
    simp only [hdbar, h0, smul_zero, norm_zero]
    rw [zero_pow two_ne_zero, zero_mul, zero_mul]
    positivity
  have h1 : ‖conjWirtingerDeriv (fun w ↦ X w * F w) w‖ ^ 2 * Real.exp (-(2 * ψ w)) ≤
      (S * D) ^ 2 := by
    have he : Real.exp (-(2 * ψ w)) = Real.exp (-ψ w) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    rw [hdbar, norm_smul, he, ← mul_pow, mul_right_comm]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hFS w) (hXD w) (norm_nonneg _) hS) 2
  simp only
  rw [mul_assoc ((S * D) ^ 2), ← Real.exp_add]
  refine mul_le_mul h1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  have h2 : ‖w - z₀‖ ≤ √(1 + ‖w - z₀‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  rw [mem_ball, dist_eq_norm, not_lt] at hw
  nlinarith

/-- The error in recovering an entire function from a cut-off of it. -/
private lemma exists_norm_sub_fockProj_le (n : ℕ) {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M) :
    ∃ c > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Cn n → ℝ, ContDiff ℝ ∞ ψ →
      (∀ z v, levi ψ z v ∈ Icc (m * ‖v‖ ^ 2) (M * ‖v‖ ^ 2)) →
      ∀ (F X : Cn n → ℂ) (z₀ : Cn n) (ρ S D : ℝ), Differentiable ℂ F → ContDiff ℝ ∞ X →
      HasCompactSupport X → 1 ≤ ρ → (∀ w ∈ ball z₀ ρ, X w = 1) →
      (∀ w, ‖conjWirtingerDeriv X w‖ ≤ D) → (∀ w, ‖F w‖ * Real.exp (-ψ w) ≤ S) →
      ‖F z₀ - fockProj ψ (fun w ↦ X w * F w) z₀‖ * Real.exp (-ψ z₀) ≤
        C * (S * D) * Real.exp (-c * ρ) := by
  obtain ⟨κ, C₁, hκ, hC₁, H⟩ := exists_isCanSol n hm
  obtain ⟨C₀, hC₀, H₀⟩ := exists_sq_le_setIntegral n hM
  set J := ∫ x : Cn n, Real.exp (-(κ / 2) * ‖x‖)
  have : 0 ≤ J := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  set K := C₀ * (Real.exp (2 * κ) * (C₁ * J)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨κ / 4, by positivity, √K, Real.sqrt_nonneg _,
    fun ψ hψ hlevi F X z₀ ρ S D hF hX hXc hρ hX1 hXD hFS ↦ ?_⟩
  have hS : 0 ≤ S := le_trans (by positivity) (hFS z₀)
  have hD : 0 ≤ D := (norm_nonneg _).trans (hXD z₀)
  have hg : ContDiff ℝ ∞ fun w ↦ X w * F w :=
    hX.mul ((hF.contDiff_of_finiteDimensional (n := ∞)).restrict_scalars ℝ)
  have hgc : HasCompactSupport fun w ↦ X w * F w := hXc.mul_right
  obtain ⟨u, hu, hloc⟩ := H ψ hψ (fun z v ↦ (hlevi z v).1) _ hg hgc
  set p := fockProj ψ (fun w ↦ X w * F w) with hp
  have hpd : Differentiable ℂ p :=
    differentiable_fockProj hm hψ (fun z v ↦ (hlevi z v).1) hg hgc
  have hbig := integral_cutoff_weight_le hκ (ψ := ψ) (z₀ := z₀) hF
    (hX.differentiable (by simp)) hS hX1 hXD hFS
  have hsq : (‖F z₀ - p z₀‖ * Real.exp (-ψ z₀)) ^ 2 ≤
      K * (S * D * Real.exp (-(κ / 4) * ρ)) ^ 2 := by
    refine (H₀ ψ hψ (fun z v ↦ (hlevi z v).2) _ (hF.fun_sub hpd) z₀).trans ?_
    have heq : ∫ w in ball z₀ 1, ‖F w - p w‖ ^ 2 * Real.exp (-(2 * ψ w)) =
        ∫ w in ball z₀ 1, ‖u w‖ ^ 2 * Real.exp (-(2 * ψ w)) := by
      refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
      simp only [hp, hu.fockProj_eq hψ.continuous, hX1 w (ball_subset_ball hρ hw), one_mul,
        sub_sub_cancel]
    rw [heq]
    have hU := (setIntegral_ball_le hκ hψ.continuous hu.smooth.continuous hu.int z₀).trans
      (mul_le_mul_of_nonneg_left ((hloc z₀).trans (mul_le_mul_of_nonneg_left hbig hC₁.le))
        (Real.exp_pos _).le)
    refine (mul_le_mul_of_nonneg_left hU hC₀).trans_eq ?_
    have he : Real.exp (-(κ / 4) * ρ) ^ 2 = Real.exp (-(κ / 2) * ρ) := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    rw [mul_pow (S * D), he, hK]
    ring
  have h2 := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul hK0, Real.sqrt_sq (by positivity)] at h2
  exact h2.trans_eq (by ring)

/-- Both estimates of the projection, with a common rate and constant: the decay away from the
support, and the error in recovering an entire function from a large cut-off of it. -/
theorem exists_fockProj_bounds (n : ℕ) {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M) :
    ∃ c > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Cn n → ℝ, ContDiff ℝ ∞ ψ →
      (∀ z v, levi ψ z v ∈ Icc (m * ‖v‖ ^ 2) (M * ‖v‖ ^ 2)) →
      (∀ (g : Cn n → ℂ) (a : Cn n) (A : ℝ), ContDiff ℝ ∞ g → 0 ≤ A →
        tsupport g ⊆ closedBall a 1 → (∀ z, ‖g z‖ ≤ A * Real.exp (ψ z)) →
        (∀ z, ‖conjWirtingerDeriv g z‖ ≤ A * Real.exp (ψ z)) →
        ∀ z, ‖fockProj ψ g z‖ * Real.exp (-ψ z) ≤ C * A * Real.exp (-c * dist z a)) ∧
      ∀ (F X : Cn n → ℂ) (z : Cn n) (ρ S D : ℝ), Differentiable ℂ F → ContDiff ℝ ∞ X →
        HasCompactSupport X → 1 ≤ ρ → (∀ w ∈ ball z ρ, X w = 1) →
        (∀ w, ‖conjWirtingerDeriv X w‖ ≤ D) → (∀ w, ‖F w‖ * Real.exp (-ψ w) ≤ S) →
        ‖F z - fockProj ψ (fun w ↦ X w * F w) z‖ * Real.exp (-ψ z) ≤
          C * (S * D) * Real.exp (-c * ρ) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_norm_fockProj_le n hm hM
  obtain ⟨c₂, hc₂, C₂, _, H₂⟩ := exists_norm_sub_fockProj_le n hm hM
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max C₁ C₂, le_max_of_le_left hC₁, fun ψ hψ hlevi ↦
    ⟨fun g a A hg hA hsupp hgA hdA z ↦ ?_, fun F X z ρ S D hF hX hXc hρ hX1 hXD hFS ↦ ?_⟩⟩
  · refine (H₁ ψ hψ hlevi g a A hg hA hsupp hgA hdA z).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)
      (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (mul_nonneg (le_max_of_le_left hC₁) hA)
    nlinarith [min_le_left c₁ c₂, dist_nonneg (x := z) (y := a)]
  · have hS : 0 ≤ S := le_trans (by positivity) (hFS z)
    have hD : 0 ≤ D := (norm_nonneg _).trans (hXD z)
    refine (H₂ ψ hψ hlevi F X z ρ S D hF hX hXc hρ hX1 hXD hFS).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hS hD))
      (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (mul_nonneg (le_max_of_le_left hC₁) (mul_nonneg hS hD))
    nlinarith [min_le_right c₁ c₂]

end FH
