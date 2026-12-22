/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Lines

/-!
# Slices: the lines `{γ} × ℂ` of a family of parallel lines

The one-dimensional masses of `log |T_γ|` and of `φ(γ, ·)`, and the decompositions of the norms on
`Γ × ℂ` and on the sequences over the lines. See `blueprint/M20_Sequences.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- The `ℓ^p` norm of a family with values in `[0, ∞]`. -/
def lpSum {ι : Type*} (p : ℝ≥0∞) (f : ι → ℝ≥0∞) : ℝ≥0∞ :=
  if p = (⊤ : ℝ≥0∞) then ⨆ i, f i else (∑' i, f i ^ p.toReal) ^ (1 / p.toReal)

/-- A cut-off function around the point `z`. -/
theorem exists_isTest_ball {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂) (z : Cn n) :
    ∃ χ : Cn n → ℝ, IsTest (ball z r₂) χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ closedBall z r₁, χ x = 1 := by
  obtain ⟨k, hk⟩ := exists_isCutoff n h₁ h₂
  have hsub : tsupport (fun x ↦ k (x - z)) ⊆ (fun x ↦ x - z) ⁻¹' tsupport k :=
    tsupport_comp_subset_preimage k (continuous_id.sub continuous_const)
  refine ⟨fun x ↦ k (x - z), ⟨hk.isTest.contDiff.comp (contDiff_id.sub contDiff_const),
    hk.isTest.hasCompactSupport.comp_homeomorph (Homeomorph.subRight z), fun x hx ↦ ?_⟩,
    fun x ↦ hk.mem_Icc _, fun x hx ↦ hk.eq_one _ ?_⟩
  · have := hk.isTest.tsupport_subset (hsub hx)
    rwa [mem_ball_zero_iff, ← dist_eq_norm] at this
  · rwa [mem_closedBall_zero_iff, ← dist_eq_norm]

/-- The mass of a `C²` plurisubharmonic function is the integral of its Levi form. -/
theorem leviMass_eq_lintegral {u : Cn n → ℝ} (hu : ContDiff ℝ 2 u) (h0 : ∀ x v, 0 ≤ levi u x v)
    (z v : Cn n) (r : ℝ) :
    leviMass u z r v = ∫⁻ x in ball z r, ENNReal.ofReal (levi u x v) := by
  have hcont : Continuous fun x ↦ levi u x v := continuous_levi hu v
  have key (χ : Cn n → ℝ) (hχ : IsTest univ χ) (hχ0 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
      ENNReal.ofReal (∫ x, u x * levi χ x v) =
        ∫⁻ x, ENNReal.ofReal (levi u x v * χ x) := by
    rw [integral_mul_levi isOpen_univ hu.contDiffOn hχ v]
    refine ofReal_integral_eq_lintegral_ofReal ?_
      (ae_of_all _ fun x ↦ mul_nonneg (h0 x v) (hχ0 x).1)
    exact (hcont.mul hχ.contDiff.continuous).integrable_of_hasCompactSupport
      hχ.hasCompactSupport.mul_left
  refine le_antisymm (iSup_le fun χ ↦ iSup_le fun hχ ↦ iSup_le fun hχ0 ↦ ?_) ?_
  · rw [key χ ⟨hχ.contDiff, hχ.hasCompactSupport, subset_univ _⟩ hχ0,
      ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ ball z r
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (h0 x v) (hχ0 x).2)
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχ.tsupport_subset h), mul_zero,
        ENNReal.ofReal_zero]
      exact bot_le
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  set e : ℕ → ℝ := fun k ↦ r - r / ((k : ℝ) + 2)
  have he0 (k : ℕ) : 0 < e k := by
    have : r / ((k : ℝ) + 2) < r := div_lt_self hr (by have := k.cast_nonneg (α := ℝ); linarith)
    exact sub_pos.2 this
  have her (k : ℕ) : e k < r := sub_lt_self _ (by positivity)
  have hmono : Monotone e := fun a b hab ↦ by
    have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    exact sub_le_sub_left (div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)) _
  have hU : ball z r = ⋃ k, ball z (e k) := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun k ↦ ball_subset_ball (her k).le)
    have ht : Tendsto e atTop (𝓝 (r - 0)) := by
      refine tendsto_const_nhds.sub (Tendsto.div_atTop tendsto_const_nhds ?_)
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    rw [sub_zero] at ht
    obtain ⟨k, hk⟩ := (ht.eventually_const_lt (mem_ball.1 hx)).exists
    exact mem_iUnion.2 ⟨k, hk⟩
  rw [hU, setLIntegral_iUnion_of_directed _
    (Monotone.directed_le fun a b hab ↦ ball_subset_ball (hmono hab))]
  refine iSup_le fun k ↦ ?_
  obtain ⟨χ, hχ, hχ0, hχ1⟩ := exists_isTest_ball (n := n) (r₁ := e k) (r₂ := (e k + r) / 2)
    (he0 k) (by linarith [her k]) z
  have hχr : IsTest (ball z r) χ :=
    ⟨hχ.contDiff, hχ.hasCompactSupport,
      hχ.tsupport_subset.trans (ball_subset_ball (by linarith [her k]))⟩
  refine le_trans ?_ (le_iSup_of_le χ (le_iSup_of_le hχr (le_iSup_of_le hχ0 le_rfl)))
  rw [key χ ⟨hχ.contDiff, hχ.hasCompactSupport, subset_univ _⟩ hχ0]
  refine le_trans (setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_)
    (setLIntegral_le_lintegral (ball z (e k)) _)
  rw [hχ1 x (ball_subset_closedBall hx), mul_one]

/-- The mass of the weight on the line `{γ} × ℂ`. -/
theorem leviMass_line {m M : ℝ} {φ : Cn 2 → ℝ} (hφ : IsWeight m M φ) (hφ2 : ContDiff ℝ 2 φ)
    (γ : ℂ) (w v : Cn 1) (s : ℝ) :
    leviMass (fun x : Cn 1 ↦ φ !₂[γ, x 0]) w s v =
      ENNReal.ofReal (‖v‖ ^ 2 * lineMass φ γ (w 0) s) := by
  have hlevi := ((isWeight_iff_of_contDiff hφ2).1 hφ).2
  set L : Cn 1 →L[ℂ] Cn 2 := (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).smulRight
    (EuclideanSpace.single 1 1) with hL
  have hg (x : Cn 1) : (!₂[γ, x 0] : Cn 2) = EuclideanSpace.single 0 γ + L x := by
    ext i
    fin_cases i <;> simp [hL]
  have han (x : Cn 1) : AnalyticAt ℂ (fun y : Cn 1 ↦ EuclideanSpace.single 0 γ + L y) x :=
    analyticAt_const.add (L.analyticAt x)
  have hsm : ContDiff ℝ 2 fun x : Cn 1 ↦ φ !₂[γ, x 0] := by
    simp only [hg]
    exact hφ2.comp (contDiff_const.add (L.restrictScalars ℝ).contDiff)
  set h : ℂ → ℝ := fun ζ ↦ (leviMatrix φ !₂[γ, ζ] 1 1).re
  have hdiag (y : Cn 2) : levi φ y (EuclideanSpace.single 1 1) = (leviMatrix φ y 1 1).re := by
    simp [levi, leviMatrix]
  have hlev (x u : Cn 1) : levi (fun x : Cn 1 ↦ φ !₂[γ, x 0]) x u = ‖u‖ ^ 2 * h (x 0) := by
    have hLu : L u = u 0 • (EuclideanSpace.single 1 1 : Cn 2) := by simp [hL]
    have hn : ‖u 0‖ = ‖u‖ := by simp [EuclideanSpace.norm_eq]
    have h2 : levi (fun x : Cn 1 ↦ φ !₂[γ, x 0]) x u = levi φ !₂[γ, x 0] (L u) := by
      simp only [hg]
      rw [levi_comp_analyticAt hφ2.contDiffAt (han x), fderiv_const_add, L.fderiv]
    rw [h2, hLu, levi_smul hφ2.contDiffAt, hn, hdiag]
  have hh0 (ζ : ℂ) : 0 ≤ h ζ := by
    have h2 := (hlevi !₂[γ, ζ] (EuclideanSpace.single 1 1)).1
    rw [hdiag] at h2
    exact le_trans (mul_nonneg hφ.pos.le (sq_nonneg _)) h2
  have hhc : Continuous h := by
    have h2 : Continuous fun ζ : ℂ ↦ (!₂[γ, ζ] : Cn 2) :=
      (PiLp.continuous_toLp 2 _).comp (by fun_prop)
    have h3 := (continuous_levi hφ2 (EuclideanSpace.single 1 1)).comp h2
    exact h3.congr fun ζ ↦ hdiag _
  rw [leviMass_eq_lintegral hsm (fun x u ↦ by
    rw [hlev]; exact mul_nonneg (sq_nonneg _) (hh0 _))]
  simp only [hlev]
  have hpre : (fun ζ : ℂ ↦ (!₂[ζ] : Cn 1)) ⁻¹' ball w s = ball (w 0) s := by
    ext ζ
    have : dist (!₂[ζ] : Cn 1) w = dist ζ (w 0) := by
      simp [EuclideanSpace.dist_eq, Real.sqrt_sq dist_nonneg]
    simp only [mem_preimage, mem_ball, this]
  rw [← measurePreserving_cn_one.setLIntegral_comp_preimage_emb measurableEmbedding_cn_one, hpre]
  simp only [Matrix.cons_val_zero]
  have hi : IntegrableOn h (ball (w 0) s) :=
    (hhc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  rw [show lineMass φ γ (w 0) s = ∫ ζ in ball (w 0) s, h ζ from rfl, ← integral_const_mul]
  exact (ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
    (ae_of_all _ fun ζ ↦ mul_nonneg (sq_nonneg _) (hh0 ζ))).symm

/-- The mass of the points of a separated set. -/
theorem leviMass_log_line {δ : ℝ} {σ : ℂ → ℂ} {Γ : Set ℂ} (hΓ : IsSeparated δ Γ)
    (hσ : Differentiable ℂ σ) (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ) (h1 : ∀ z ∈ Γ, deriv σ z ≠ 0)
    (w v : Cn 1) (s : ℝ) :
    leviMass (fun x : Cn 1 ↦ Real.log ‖σ (x 0)‖) w s v =
      ENNReal.ofReal (Real.pi / 2 * ‖v‖ ^ 2 * count Γ (w 0) s) := by
  classical
  set e : ℂ → Cn 1 := fun ζ ↦ !₂[ζ] with he
  have hdist (ζ : ℂ) : dist (e ζ) w = dist ζ (w 0) := by
    simp [he, EuclideanSpace.dist_eq, Real.sqrt_sq dist_nonneg]
  have hfin : (Γ ∩ ball (w 0) s).Finite :=
    (hΓ.finite_inter (isCompact_closedBall (w 0) s)).subset
      (inter_subset_inter_right _ ball_subset_closedBall)
  set F := hfin.toFinset with hF
  have hcount : count Γ (w 0) s = F.card := by
    rw [count, ncard_eq_toFinset_card _ hfin]
  have hsum (χ : Cn 1 → ℝ) (hχ : IsTest (ball w s) χ) :
      ∫ x, Real.log ‖σ (x 0)‖ * levi χ x v = Real.pi / 2 * ‖v‖ ^ 2 * ∑ a ∈ F, χ (e a) := by
    rw [integral_log_norm_mul_levi_one hΓ hσ h0 h1
      ⟨hχ.contDiff, hχ.hasCompactSupport, subset_univ _⟩ v]
    congr 1
    change ∑' γ : Γ, χ (e γ) = _
    rw [tsum_subtype Γ fun a ↦ χ (e a), tsum_eq_sum (s := F)]
    · refine Finset.sum_congr rfl fun a ha ↦ indicator_of_mem ?_ fun a ↦ χ (e a)
      rw [hF, Finite.mem_toFinset] at ha
      exact ha.1
    · refine fun a ha ↦ indicator_apply_eq_zero.2 fun haΓ ↦
        image_eq_zero_of_notMem_tsupport fun hat ↦ ha ?_
      have := hχ.tsupport_subset hat
      rw [mem_ball, hdist] at this
      rw [hF, Finite.mem_toFinset]
      exact ⟨haΓ, this⟩
  have hC : 0 ≤ Real.pi / 2 * ‖v‖ ^ 2 := by positivity
  refine le_antisymm (iSup_le fun χ ↦ iSup_le fun hχ ↦ iSup_le fun hχ0 ↦ ?_) ?_
  · rw [hsum χ hχ, hcount]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC)
    exact (Finset.sum_le_sum fun a _ ↦ (hχ0 (e a)).2).trans (by simp)
  rcases F.eq_empty_or_nonempty with hF0 | hF0
  · simp [hcount, hF0]
  have hFb (a) (ha : a ∈ F) : dist a (w 0) < s := by
    rw [hF, Finite.mem_toFinset] at ha
    exact ha.2
  have hs : 0 < s := by
    obtain ⟨a, ha⟩ := hF0
    exact dist_nonneg.trans_lt (hFb a ha)
  set t : ℝ := max (s / 2) (F.sup' hF0 fun a ↦ dist a (w 0))
  have hts : t < s := max_lt (half_lt_self hs) ((Finset.sup'_lt_iff hF0).2 hFb)
  obtain ⟨χ, hχ, hχ0, hχ1⟩ := exists_isTest_ball (n := 1) (r₁ := t) (r₂ := (t + s) / 2)
    ((half_pos hs).trans_le (le_max_left _ _)) (by linarith) w
  have hχs : IsTest (ball w s) χ :=
    ⟨hχ.contDiff, hχ.hasCompactSupport,
      hχ.tsupport_subset.trans (ball_subset_ball (by linarith))⟩
  refine le_trans (le_of_eq ?_) (le_iSup_of_le χ (le_iSup_of_le hχs (le_iSup_of_le hχ0 le_rfl)))
  rw [hsum χ hχs, hcount]
  have h2 (a) (ha : a ∈ F) : χ (e a) = 1 := by
    refine hχ1 _ ?_
    rw [mem_closedBall, hdist]
    exact (Finset.le_sup' (fun a ↦ dist a (w 0)) ha).trans (le_max_right _ _)
  rw [Finset.sum_congr rfl h2]
  simp

/-- On a discrete zero set in `ℂ` every function is holomorphic. -/
theorem isHolomorphicOn_of_isSeparated {δ : ℝ} {σ : ℂ → ℂ} {Γ : Set ℂ} (hΓ : IsSeparated δ Γ)
    (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ) (f : Cn 1 → ℂ) :
    IsHolomorphicOn (fun x : Cn 1 ↦ σ (x 0)) f := by
  intro w hw
  have hwΓ : w 0 ∈ Γ := (h0 _).1 hw
  refine ⟨fun _ ↦ f w, analyticAt_const, ?_⟩
  have hc : Continuous fun x : Cn 1 ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).continuous
  filter_upwards [hc.continuousAt.eventually (ball_mem_nhds (w 0) hΓ.1)] with z hz hzW
  have h2 : z 0 = w 0 := by
    by_contra h
    exact (hΓ.2 _ ((h0 _).1 hzW) _ hwΓ h).not_gt (mem_ball.1 hz)
  congr 1
  ext i
  rw [Subsingleton.elim i 0, h2]

/-- The norm on the sequence is the `ℓ^p` sum of the norms on the lines. -/
theorem seqNorm_lineSeq {φ : Cn 2 → ℝ} (hφ : Continuous φ) {δ : ℝ} {Γ : Set ℂ}
    {Λ : ℂ → Set ℂ} (hΛ : ∀ γ ∈ Γ, IsSeparated δ (Λ γ))
    {τ : ℂ → ℂ → ℂ} (hτ : ∀ γ ∈ Γ, IsDefining (fun x : Cn 1 ↦ τ γ (x 0)))
    (h0 : ∀ γ ∈ Γ, ∀ z, τ γ z = 0 ↔ z ∈ Λ γ) {p : ℝ≥0∞} (hp : p ≠ 0) (f : Cn 2 → ℂ) :
    seqNorm φ p (lineSeq Γ Λ) f = lpSum p (fun γ : Γ ↦
      traceNorm (fun x : Cn 1 ↦ φ !₂[(γ : ℂ), x 0]) p (fun x : Cn 1 ↦ τ γ (x 0))
        (fun x ↦ f !₂[(γ : ℂ), x 0])) := by
  have hpt (γ : ℂ) (y : Cn 1) (hy : y ∈ zeroSet (fun x : Cn 1 ↦ τ γ (x 0))) (hγ : γ ∈ Γ) :
      (!₂[γ, y 0] : Cn 2) ∈ lineSeq Γ Λ := by
    exact ⟨by simpa using hγ, by simpa using (h0 γ hγ _).1 hy⟩
  have hφc (γ : ℂ) : Continuous fun x : Cn 1 ↦ φ !₂[γ, x 0] :=
    hφ.comp ((PiLp.continuous_toLp 2 _).comp (by fun_prop))
  have he (γ : ℂ) (x : Cn 2) (hx : x 0 = γ) : (!₂[γ, x 1] : Cn 2) = x := by
    ext i
    fin_cases i <;> simp [hx]
  by_cases hp' : p = ⊤
  · subst hp'
    simp only [seqNorm, lpSum, traceNorm, ↓reduceIte]
    refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (iSup_le fun γ ↦ iSup₂_le fun y hy ↦ ?_)
    · refine le_iSup_of_le ⟨x 0, hx.1⟩ ?_
      have hy : (!₂[x 1] : Cn 1) ∈ zeroSet (fun y : Cn 1 ↦ τ (x 0) (y 0)) :=
        (h0 _ hx.1 _).2 hx.2
      refine le_iSup₂_of_le _ hy (le_of_eq ?_)
      simp only [Matrix.cons_val_zero, he (x 0) x rfl]
    · exact le_iSup₂_of_le _ (hpt γ y hy γ.property) le_rfl
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  simp only [seqNorm, lpSum, ite_eq_right hp']
  congr 1
  have hline (γ : Γ) : traceNorm (fun x : Cn 1 ↦ φ !₂[(γ : ℂ), x 0]) p
      (fun x : Cn 1 ↦ τ γ (x 0)) (fun x ↦ f !₂[(γ : ℂ), x 0]) ^ p.toReal =
        ∑' l : Λ γ, ENNReal.ofReal (‖f !₂[(γ : ℂ), l]‖ * Real.exp (-φ !₂[(γ : ℂ), l]))
          ^ p.toReal := by
    rw [traceNorm_rpow hp hp' (hτ γ γ.property)
      (isHolomorphicOn_of_isSeparated (hΛ γ γ.property) (h0 γ γ.property) _) (hφc γ),
      lintegral_area_one (h0 γ γ.property) (hΛ γ γ.property).countable]
    refine tsum_congr fun l ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le]
    rfl
  simp only [hline]
  set E : (Σ γ : Γ, Λ γ) → lineSeq Γ Λ := fun a ↦
    ⟨!₂[(a.1 : ℂ), (a.2 : ℂ)], a.1.property, a.2.property⟩
  have hEb : Function.Bijective E := by
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ h
      have h1 := congrArg (fun x : lineSeq Γ Λ ↦ (x : Cn 2) 0) h
      have h2 := congrArg (fun x : lineSeq Γ Λ ↦ (x : Cn 2) 1) h
      simp only [E, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h1 h2
      subst h1 h2
      rfl
    · rintro ⟨x, hx⟩
      exact ⟨⟨⟨x 0, hx.1⟩, ⟨x 1, hx.2⟩⟩, Subtype.ext (he (x 0) x rfl)⟩
  rw [← (Equiv.ofBijective E hEb).tsum_eq, tsum_sigma']
  rfl

/-- The norm on `Γ × ℂ` is, up to a universal factor, the `ℓ^p` sum of the norms on the lines. -/
theorem exists_traceNorm_lines {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ b : ℝ≥0, 0 < b ∧ ∀ (φ : Cn 2 → ℝ) (σ : ℂ → ℂ) (Γ : Set ℂ), Continuous φ →
      IsDefining (fun x : Cn 2 ↦ σ (x 0)) → (∀ z, σ z = 0 ↔ z ∈ Γ) → Γ.Countable →
      ∀ f : Cn 2 → ℂ, IsHolomorphicOn (fun x : Cn 2 ↦ σ (x 0)) f →
        (∀ γ ∈ Γ, Continuous fun x : Cn 1 ↦ f !₂[γ, x 0]) →
        traceNorm φ p (fun x : Cn 2 ↦ σ (x 0)) f = b * lpSum p (fun γ : Γ ↦
          fockNorm (fun x : Cn 1 ↦ φ !₂[(γ : ℂ), x 0]) p (fun x ↦ f !₂[(γ : ℂ), x 0])) := by
  obtain ⟨a, ha, H⟩ := exists_lintegral_area_two
  set b : ℝ≥0 := if p = ⊤ then 1 else a ^ p.toReal⁻¹ with hb
  have hb0 : 0 < b := by
    rw [hb]
    split_ifs
    · exact one_pos
    · exact NNReal.rpow_pos ha
  refine ⟨b, hb0, fun φ σ Γ hφ hT h0 hΓ f hf hfc ↦ ?_⟩
  have hmem (γ : ℂ) (hγ : γ ∈ Γ) (ζ : ℂ) :
      (!₂[γ, ζ] : Cn 2) ∈ zeroSet (fun x : Cn 2 ↦ σ (x 0)) := (h0 γ).2 hγ
  have he (x : Cn 2) : (!₂[x 0, x 1] : Cn 2) = x := by
    ext i
    fin_cases i <;> simp
  by_cases hp' : p = ⊤
  · subst hp'
    simp only [hb, lpSum, traceNorm, fockNorm, ↓reduceIte, ENNReal.coe_one, one_mul]
    refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (iSup_le fun γ ↦ iSup_le fun y ↦ ?_)
    · refine le_iSup_of_le ⟨x 0, (h0 _).1 hx⟩ (le_iSup_of_le (!₂[x 1]) (le_of_eq ?_))
      simp only [Matrix.cons_val_zero, he x]
    · exact le_iSup₂_of_le _ (hmem γ γ.property (y 0)) le_rfl
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hbq : (b : ℝ≥0∞) ^ p.toReal = a := by
    rw [hb, ite_eq_right hp', ← ENNReal.coe_rpow_of_nonneg _ hq0.le, NNReal.rpow_inv_rpow hq0.ne']
  refine (ENNReal.rpow_left_injective hq0.ne') ?_
  simp only [lpSum, ite_eq_right hp']
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, hbq, one_div, ENNReal.rpow_inv_rpow hq0.ne',
    traceNorm_rpow hp hp' hT hf hφ]
  set g : Cn 2 → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((‖f z‖ * Real.exp (-φ z)) ^ p.toReal)
  set W := zeroSet (fun x : Cn 2 ↦ σ (x 0))
  have hWm : MeasurableSet W := hT.isClosed_zeroSet.measurableSet
  have hgW : ContinuousOn g W := by
    refine ENNReal.continuous_ofReal.comp_continuousOn (ContinuousOn.rpow_const ?_
      fun _ _ ↦ Or.inr hq0.le)
    exact hf.continuousOn.norm.mul (Real.continuous_exp.comp hφ.neg).continuousOn
  classical
  have hg' : Measurable (W.piecewise g 0) :=
    hgW.measurable_piecewise continuousOn_const hWm
  have hae : ∫⁻ z, g z ∂area (fun x : Cn 2 ↦ σ (x 0)) =
      ∫⁻ z, W.piecewise g 0 z ∂area (fun x : Cn 2 ↦ σ (x 0)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := μH[(2 * (2 : ℕ) - 2 : ℝ)]) hWm] with z hz
    rw [piecewise_eq_of_mem _ _ _ hz]
  rw [hae, H σ Γ h0 hΓ _ hg']
  congr 1
  refine tsum_congr fun γ ↦ ?_
  have hc : Continuous fun y : Cn 1 ↦ φ !₂[(γ : ℂ), y 0] :=
    hφ.comp ((PiLp.continuous_toLp 2 _).comp (by fun_prop))
  rw [fockNorm_rpow hp hp' (hfc γ γ.property) hc,
    ← measurePreserving_cn_one.lintegral_comp_emb measurableEmbedding_cn_one]
  refine lintegral_congr fun ζ ↦ ?_
  rw [piecewise_eq_of_mem _ _ _ (hmem γ γ.property ζ)]
  rfl

/-- `lpSum` is monotone and homogeneous. -/
theorem lpSum_le_mul {ι : Type*} {p : ℝ≥0∞} (hp : p ≠ 0) {f g : ι → ℝ≥0∞} {K : ℝ≥0∞}
    (h : ∀ i, f i ≤ K * g i) : lpSum p f ≤ K * lpSum p g := by
  unfold lpSum
  split_ifs with hp'
  · rw [ENNReal.mul_iSup]
    exact iSup_mono h
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have h2 : ∑' i, f i ^ p.toReal ≤ K ^ p.toReal * ∑' i, g i ^ p.toReal := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i ↦ ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    exact ENNReal.rpow_le_rpow (h i) hq0.le
  refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div, ENNReal.rpow_rpow_inv hq0.ne']

/-- Each term is bounded by the `ℓ^p` norm. -/
theorem le_lpSum {ι : Type*} {p : ℝ≥0∞} (hp : p ≠ 0) (f : ι → ℝ≥0∞) (i : ι) :
    f i ≤ lpSum p f := by
  unfold lpSum
  split_ifs with hp'
  · exact le_iSup f i
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  rw [one_div, ENNReal.le_rpow_inv_iff hq0]
  exact le_tsum (fun j ↦ f j ^ p.toReal) i

end FH
