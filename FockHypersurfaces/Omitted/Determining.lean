/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Omitted.WeakLimitFlat
public import FockHypersurfaces.Sampling
import FockHypersurfaces.Omitted.FlatCondition
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Lemmas 6.5, 6.6 and 6.7: weak limits, density and sampling

See `blueprint/M21_Omitted.md`, part B.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace FH

variable {n : ℕ} {m M ε : ℝ} {φ ψ : Cn n → ℝ} {T S : Cn n → ℂ}

/-- Locally uniformly convergent continuous functions are uniformly bounded above on compact
sets. -/
private lemma exists_le_of_tendstoLocallyUniformly {q : ℕ → Cn n → ℝ} {u : Cn n → ℝ}
    (hq : ∀ k, Continuous (q k)) (hu : Continuous u) (h : TendstoLocallyUniformly q u atTop)
    {K : Set (Cn n)} (hK : IsCompact K) : ∃ B : ℝ, ∀ k, ∀ z ∈ K, q k z ≤ B := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hu.continuousOn
  have huc := (tendstoLocallyUniformly_iff_forall_isCompact.1 h) K hK
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 huc) 1 one_pos)
  choose C hC using fun k ↦ hK.exists_bound_of_continuousOn (hq k).continuousOn
  refine ⟨|B| + 1 + ∑ k ∈ Finset.range N, |C k|, fun k z hz ↦ ?_⟩
  have hs : 0 ≤ ∑ k ∈ Finset.range N, |C k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hk : k < N
  · have h1 : |C k| ≤ ∑ j ∈ Finset.range N, |C j| :=
      Finset.single_le_sum (f := fun j ↦ |C j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 hk)
    have h2 : q k z ≤ C k := (le_abs_self _).trans (hC k z hz)
    linarith [le_abs_self (C k), abs_nonneg B]
  · have h1 := hN k (not_lt.1 hk) z hz
    rw [Real.dist_eq, abs_sub_comm] at h1
    have h2 : u z ≤ B := (le_abs_self _).trans (hB z hz)
    linarith [le_abs_self (q k z - u z), le_abs_self B]

/-- If the sampling inequality fails for `BF^∞_φ`, there are normalized functions that are
arbitrarily small on `W`. -/
private lemma exists_small_on_zeroSet (h : ¬IsSampling φ ∞ T) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Cn n → ℂ) (a : Cn n), Differentiable ℂ F ∧ (∀ z, ‖F z‖ * Real.exp (-φ z) ≤ 1) ∧
      (∀ w ∈ zeroSet T, ‖F w‖ * Real.exp (-φ w) ≤ ε) ∧ 1 / 2 ≤ ‖F a‖ * Real.exp (-φ a) := by
  have htr (F : Cn n → ℂ) : traceNorm φ ∞ T F ≤ fockNorm φ ∞ F := by
    simp only [traceNorm, fockNorm, ite_true]
    exact iSup₂_le fun z _ ↦ le_iSup (fun z ↦ ENNReal.ofReal (‖F z‖ * Real.exp (-φ z))) z
  obtain ⟨F, hF, hlt⟩ : ∃ F, MemFock φ ∞ F ∧
      ENNReal.ofReal ε⁻¹ * traceNorm φ ∞ T F < fockNorm φ ∞ F := by
    by_contra! hcon
    refine h ⟨max ε⁻¹.toNNReal 1, fun F hF ↦ ⟨?_, ?_⟩⟩
    · exact (hcon F hF).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_left _ _)) _)
    · exact (htr F).trans (le_mul_of_one_le_left' (ENNReal.coe_le_coe.2 (le_max_right _ _)))
  have htop : fockNorm φ ∞ F ≠ ⊤ := hF.2.ne
  set N := (fockNorm φ ∞ F).toReal
  have hN0 : 0 < N := ENNReal.toReal_pos (ne_bot_of_gt hlt) htop
  have hsup : fockNorm φ ∞ F = ⨆ z, ENNReal.ofReal (‖F z‖ * Real.exp (-φ z)) := ite_eq_left rfl
  have hle (z : Cn n) : ‖F z‖ * Real.exp (-φ z) ≤ N :=
    (ENNReal.ofReal_le_iff_le_toReal htop).1
      (hsup ▸ le_iSup (fun z ↦ ENNReal.ofReal (‖F z‖ * Real.exp (-φ z))) z)
  obtain ⟨a, ha⟩ : ∃ a, N / 2 < ‖F a‖ * Real.exp (-φ a) := by
    by_contra! hcon
    have : fockNorm φ ∞ F ≤ ENNReal.ofReal (N / 2) :=
      hsup ▸ iSup_le fun z ↦ ENNReal.ofReal_le_ofReal (hcon z)
    have := ENNReal.toReal_le_of_le_ofReal (by positivity) this
    linarith
  have hnorm (z : Cn n) : ‖(N⁻¹ : ℂ) * F z‖ * Real.exp (-φ z)
      = ‖F z‖ * Real.exp (-φ z) / N := by
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hN0.le]
    ring
  refine ⟨fun z ↦ (N⁻¹ : ℂ) * F z, a, hF.1.const_mul _, fun z ↦ ?_, fun w hw ↦ ?_, ?_⟩
  · rw [hnorm, div_le_one hN0]; exact hle z
  · rw [hnorm, div_le_iff₀ hN0]
    have h1 : ENNReal.ofReal (‖F w‖ * Real.exp (-φ w)) ≤ traceNorm φ ∞ T F := by
      rw [traceNorm, ite_eq_left rfl]
      exact le_iSup₂ (f := fun z _ ↦ ENNReal.ofReal (‖F z‖ * Real.exp (-φ z))) w hw
    have h2 := (mul_le_mul_right h1 (ENNReal.ofReal ε⁻¹)).trans hlt.le
    rw [← ENNReal.ofReal_mul (by positivity)] at h2
    have h3 : ε⁻¹ * (‖F w‖ * Real.exp (-φ w)) ≤ N :=
      (ENNReal.ofReal_le_iff_le_toReal htop).1 h2
    rwa [inv_mul_le_iff₀ hε] at h3
  · rw [hnorm, le_div_iff₀ hN0]
    linarith

/-- The limit of normalized functions that are small on the translates of `W` is a non-zero
function of `BF^∞_ψ` that vanishes on `V`. -/
private lemma not_isDetermining_of_tendsto {F : ℕ → Cn n → ℂ} {q : ℕ → Cn n → ℝ}
    {H : ℕ → Cn n → ℂ} (hF : ∀ k, Differentiable ℂ (F k)) (hH : ∀ k, Differentiable ℂ (H k))
    (hq : ∀ k, Continuous (q k)) (hψ : Continuous ψ) (hqψ : TendstoLocallyUniformly q ψ atTop)
    (hle : ∀ k z, ‖F k z * cexp (-H k z)‖ ≤ Real.exp (q k z))
    (h0 : ∀ k, Real.exp (q k 0) / 2 ≤ ‖F k 0 * cexp (-H k 0)‖)
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hV : ∀ w ∈ zeroSet S, ∃ b : ℕ → Cn n, Tendsto b atTop (𝓝 w) ∧
      ∀ᶠ k in atTop, ‖F k (b k) * cexp (-H k (b k))‖ ≤ Real.exp (q k (b k)) * d k) :
    ¬IsDetermining ψ S := by
  set G : ℕ → Cn n → ℂ := fun k z ↦ F k z * cexp (-H k z)
  have hGd (k : ℕ) : Differentiable ℂ (G k) := (hF k).mul (hH k).neg.cexp
  have hbdd : TauCeti.IsLocallyBoundedOn G univ := by
    refine TauCeti.isLocallyBoundedOn_def.2 fun K _ hK ↦ ?_
    obtain ⟨B, hB⟩ := exists_le_of_tendstoLocallyUniformly hq hψ hqψ hK
    exact ⟨Real.exp B, fun k z hz ↦ (hle k z).trans (Real.exp_le_exp.2 (hB k z hz))⟩
  obtain ⟨κ, g, hκ, hg, hconv⟩ :=
    TauCeti.montel isOpen_univ (fun k ↦ (hGd k).differentiableOn) hbdd
  rw [differentiableOn_univ] at hg
  rw [tendstoLocallyUniformlyOn_univ] at hconv
  have hlim {b : ℕ → Cn n} {w : Cn n} (hb : Tendsto (fun k ↦ b (κ k)) atTop (𝓝 w)) :
      Tendsto (fun k ↦ ‖G (κ k) (b (κ k))‖) atTop (𝓝 ‖g w‖) ∧
        Tendsto (fun k ↦ Real.exp (q (κ k) (b (κ k)))) atTop (𝓝 (Real.exp (ψ w))) := by
    have h1 := tendstoLocallyUniformlyOn_univ.2 hconv
    have h2 : TendstoLocallyUniformly (fun k ↦ q (κ k)) ψ atTop := fun u hu x ↦ by
      obtain ⟨t, ht, h⟩ := hqψ u hu x
      exact ⟨t, ht, hκ.tendsto_atTop.eventually h⟩
    refine ⟨(h1.tendsto_comp hg.continuous.continuousWithinAt (mem_univ w)
      (tendsto_nhdsWithin_iff.2 ⟨hb, by simp⟩)).norm, Tendsto.rexp ?_⟩
    exact (tendstoLocallyUniformlyOn_univ.2 h2).tendsto_comp hψ.continuousWithinAt (mem_univ w)
      (tendsto_nhdsWithin_iff.2 ⟨hb, by simp⟩)
  intro hdet
  have hup (z : Cn n) : ‖g z‖ ≤ Real.exp (ψ z) := by
    have h := hlim (b := fun _ ↦ z) (w := z) tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' h.1 h.2 fun k ↦ hle (κ k) z
  have hmem : MemFock ψ ∞ g := by
    refine ⟨hg, lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
    rw [fockNorm, ite_eq_left rfl]
    refine iSup_le fun z ↦ ENNReal.ofReal_le_one.2 ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact hup z
  have hzero : ∀ w ∈ zeroSet S, g w = 0 := by
    intro w hw
    obtain ⟨b, hb, hbd⟩ := hV w hw
    have h := hlim (b := b) (hb.comp hκ.tendsto_atTop)
    have h2 := h.2.mul (hd.comp hκ.tendsto_atTop)
    rw [mul_zero] at h2
    exact norm_le_zero_iff.1
      (le_of_tendsto_of_tendsto h.1 h2 (hκ.tendsto_atTop.eventually hbd))
  have h := hlim (b := fun _ ↦ 0) (w := 0) tendsto_const_nhds
  have hlow : Real.exp (ψ 0) / 2 ≤ ‖g 0‖ :=
    le_of_tendsto_of_tendsto' (h.2.div_const 2) h.1 fun k ↦ h0 (κ k)
  rw [hdet g hmem hzero 0, norm_zero] at hlow
  linarith [Real.exp_pos (ψ 0)]

/-! ### Lemma 6.5 -/

/-- Pointwise convergence of real quadratic forms on a finite-dimensional space implies
convergence along convergent vectors. -/
private lemma tendsto_quadratic {Q : ℕ → Cn n → ℝ} {Q₀ : Cn n → ℝ}
    (hQ : ∀ x, Tendsto (fun k ↦ Q k x) atTop (𝓝 (Q₀ x)))
    {ι : Type*} [Fintype ι] (e : Module.Basis ι ℝ (Cn n))
    (hform : ∀ k x, Q k x
      = ∑ i, ∑ j, e.repr x i * e.repr x j * ((Q k (e i + e j) - Q k (e i) - Q k (e j)) / 2))
    (hform₀ : ∀ x, Q₀ x
      = ∑ i, ∑ j, e.repr x i * e.repr x j * ((Q₀ (e i + e j) - Q₀ (e i) - Q₀ (e j)) / 2))
    {v : ℕ → Cn n} {v₀ : Cn n} (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun k ↦ Q k (v k)) atTop (𝓝 (Q₀ v₀)) := by
  have hc (i : ι) : Tendsto (fun k ↦ e.repr (v k) i) atTop (𝓝 (e.repr v₀ i)) :=
    ((e.coord i).continuous_of_finiteDimensional.tendsto v₀).comp hv
  rw [hform₀]
  refine (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
    ((hc i).mul (hc j)).mul (((hQ _).sub (hQ _)).sub (hQ _) |>.div_const 2)).congr fun k ↦ ?_
  exact (hform k (v k)).symm

private lemma levi_eq_sum (χ : Cn n → ℝ) (z : Cn n) {ι : Type*} [Fintype ι]
    (e : Module.Basis ι ℝ (Cn n)) (x : Cn n) :
    levi χ z x = ∑ i, ∑ j, e.repr x i * e.repr x j
      * ((levi χ z (e i + e j) - levi χ z (e i) - levi χ z (e j)) / 2) := by
  set D := fderiv ℝ (fderiv ℝ χ) z
  set J : Cn n →ₗ[ℝ] Cn n := (I • LinearMap.id : Cn n →ₗ[ℂ] Cn n).restrictScalars ℝ
  set B : LinearMap.BilinForm ℝ (Cn n) := D.toLinearMap₁₂ + D.toLinearMap₁₂.compl₁₂ J J
  have hB (y : Cn n) : levi χ z y = B y y / 4 := rfl
  have hexp : B x x = ∑ i, ∑ j, e.repr x i * e.repr x j * B (e i) (e j) := by
    conv_lhs => rw [← e.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hswap : ∑ i, ∑ j, e.repr x i * e.repr x j * B (e i) (e j)
      = ∑ i, ∑ j, e.repr x i * e.repr x j * B (e j) (e i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 (i j : ι) : (levi χ z (e i + e j) - levi χ z (e i) - levi χ z (e j)) / 2
      = (B (e i) (e j) + B (e j) (e i)) / 8 := by
    simp only [hB, map_add, LinearMap.add_apply]
    ring
  have h3 : ∑ i, ∑ j, e.repr x i * e.repr x j * ((B (e i) (e j) + B (e j) (e i)) / 8)
      = ((∑ i, ∑ j, e.repr x i * e.repr x j * B (e i) (e j))
        + ∑ i, ∑ j, e.repr x i * e.repr x j * B (e j) (e i)) / 8 := by
    simp only [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [h2]
  rw [h3, ← hswap, ← hexp, hB]
  ring

private lemma integral_mul_levi_eq_sum {u χ : Cn n → ℝ} (hu : LocallyIntegrable u)
    (hχ : IsTest univ χ) {ι : Type*} [Fintype ι] (e : Module.Basis ι ℝ (Cn n)) (x : Cn n) :
    ∫ z, u z * levi χ z x = ∑ i, ∑ j, e.repr x i * e.repr x j
      * (((∫ z, u z * levi χ z (e i + e j)) - (∫ z, u z * levi χ z (e i))
        - ∫ z, u z * levi χ z (e j)) / 2) := by
  have hi (v : Cn n) := integrable_mul_levi hu hχ v
  set g : ι → ι → Cn n → ℝ := fun i j z ↦ e.repr x i * e.repr x j
    * ((u z * levi χ z (e i + e j) - u z * levi χ z (e i) - u z * levi χ z (e j)) / 2) with hg
  have hgi (i j : ι) : Integrable (g i j) :=
    ((((hi _).sub (hi _)).sub (hi _)).div_const 2).const_mul _
  have hrw : (fun z ↦ u z * levi χ z x) = fun z ↦ ∑ i, ∑ j, g i j z := by
    funext z
    rw [levi_eq_sum χ z e x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hg]
    ring
  rw [hrw, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hgi i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hgi i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : Integrable fun z ↦ u z * levi χ z (e i + e j) - u z * levi χ z (e i) :=
    (hi _).sub (hi _)
  simp only [hg]
  rw [integral_const_mul, integral_div, integral_sub hij (hi _), integral_sub (hi _) (hi _)]

/-- Weak convergence passes to convergent directions. -/
private lemma tendsto_integral_mul_levi {u : ℕ → Cn n → ℝ} {u₀ χ : Cn n → ℝ}
    (h : LeviTendsto u u₀) (hu : ∀ k, LocallyIntegrable (u k)) (hu₀ : LocallyIntegrable u₀)
    (hχ : IsTest univ χ) {v : ℕ → Cn n} {v₀ : Cn n} (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun k ↦ ∫ z, u k z * levi χ z (v k)) atTop (𝓝 (∫ z, u₀ z * levi χ z v₀)) :=
  tendsto_quadratic (h χ hχ) (Module.finBasis ℝ (Cn n))
    (fun k ↦ integral_mul_levi_eq_sum (hu k) hχ _)
    (integral_mul_levi_eq_sum hu₀ hχ _) hv

private lemma integral_comp_add_mul_levi (u k : Cn n → ℝ) (a z v : Cn n) :
    ∫ x, u (x + a) * levi (fun y ↦ k (y - z)) x v
      = ∫ x, u x * levi (fun y ↦ k (y - (z + a))) x v := by
  rw [← integral_add_right_eq_self (fun x ↦ u x * levi (fun y ↦ k (y - (z + a))) x v) a]
  congr 1 with x
  rw [levi_comp_sub, levi_comp_sub, add_sub_add_right_eq_sub]

/-- At each point, a lower bound of the density gives a unit direction in which the inequality
holds for the averages. -/
private lemma exists_direction (hT : IsDefining T) {α : ℝ} (hα : 0 ≤ α)
    {r r' : ℝ} {k' k'' : Cn n → ℝ} (hk' : IsCutoff r r' k') (hk'' : IsTest (ball 0 r) k'')
    (h01 : ∀ x, k'' x ∈ Icc (0 : ℝ) 1) {w : Cn n}
    (h : ENNReal.ofReal α < density φ T w r) :
    ∃ v : Cn n, ‖v‖ = 1 ∧ α * (∫ x, φ x * levi (fun y ↦ k'' (y - w)) x v)
      ≤ ∫ x, Real.log ‖T x‖ * levi (fun y ↦ k' (y - w)) x v := by
  obtain ⟨v, hv⟩ := lt_iSup_iff.1 h
  obtain ⟨hv0, hlt⟩ := lt_iSup_iff.1 hv
  have h0 := hT.exists_ne_zero
  have hui := locallyIntegrable_log_norm hT.differentiable h0
  have hχ' := hk'.isTest.to_univ.comp_sub_univ w
  have hχ'' := hk''.to_univ.comp_sub_univ w
  have h1 : ENNReal.ofReal (∫ x, φ x * levi (fun y ↦ k'' (y - w)) x v) ≤ leviMass φ w r v :=
    le_iSup_of_le (fun y ↦ k'' (y - w)) (le_iSup₂_of_le (hk''.comp_sub w) (fun x ↦ h01 _) le_rfl)
  have h2 := leviMass_log_le hT.differentiable h0 hk' w v
  rw [levi_avg hk'.isTest.to_univ hui] at h2
  have h3 := (mul_le_mul_right h1 (ENNReal.ofReal α)).trans
    ((ENNReal.mul_le_of_le_div hlt.le).trans h2)
  have hpos : 0 ≤ ∫ x, Real.log ‖T x‖ * levi (fun y ↦ k' (y - w)) x v :=
    integral_log_norm_mul_levi_nonneg hT.differentiable h0 hχ' (fun x ↦ (hk'.mem_Icc _).1) v
  rw [← ENNReal.ofReal_mul hα, ENNReal.ofReal_le_ofReal_iff hpos] at h3
  set c : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) with hc
  refine ⟨c • v, ?_, ?_⟩
  · rw [norm_smul, hc, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
  have hsm (χ : Cn n → ℝ) (hχ : IsTest univ χ) (u : Cn n → ℝ) :
      ∫ x, u x * levi χ x (c • v) = ‖c‖ ^ 2 * ∫ x, u x * levi χ x v := by
    rw [← integral_const_mul]
    congr 1 with x
    rw [levi_smul (hχ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt]
    ring
  rw [hsm _ hχ'', hsm _ hχ', mul_left_comm]
  exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

/-- The inequality between the averages passes to the weak limit. -/
private lemma exists_direction_limit (hφ : Continuous φ) (hψ : Continuous ψ)
    (hT : IsDefining T) (hS : IsDefining S) {a : ℕ → Cn n}
    (hlT : LeviTendsto (fun k z ↦ Real.log ‖T (z + a k)‖) (fun z ↦ Real.log ‖S z‖))
    (hlφ : LeviTendsto (fun k z ↦ φ (z + a k)) ψ) {α : ℝ} (hα : 0 ≤ α)
    {r r' : ℝ} {k' k'' : Cn n → ℝ} (hk' : IsCutoff r r' k') (hk'' : IsTest (ball 0 r) k'')
    (h01 : ∀ x, k'' x ∈ Icc (0 : ℝ) 1) (z : Cn n)
    (h : ∀ w, ENNReal.ofReal α < density φ T w r) :
    ∃ v : Cn n, ‖v‖ = 1 ∧ α * (∫ x, ψ x * levi (fun y ↦ k'' (y - z)) x v)
      ≤ ∫ x, Real.log ‖S x‖ * levi (fun y ↦ k' (y - z)) x v := by
  choose v hv1 hv using fun k ↦ exists_direction (φ := φ) hT hα hk' hk'' h01 (h (z + a k))
  obtain ⟨v₀, hv₀, κ, hκ, hlim⟩ := (isCompact_sphere (0 : Cn n) 1).tendsto_subseq
    (x := v) fun k ↦ mem_sphere_zero_iff_norm.2 (hv1 k)
  refine ⟨v₀, mem_sphere_zero_iff_norm.1 hv₀, ?_⟩
  have hχ' := hk'.isTest.to_univ.comp_sub_univ z
  have hχ'' := hk''.to_univ.comp_sub_univ z
  have h1 : Tendsto (fun k ↦ ∫ x, φ (x + a (κ k)) * levi (fun y ↦ k'' (y - z)) x (v (κ k)))
      atTop (𝓝 (∫ x, ψ x * levi (fun y ↦ k'' (y - z)) x v₀)) :=
    tendsto_integral_mul_levi (u := fun k x ↦ φ (x + a (κ k)))
      (fun χ hχ w ↦ (hlφ χ hχ w).comp hκ.tendsto_atTop)
      (fun k ↦ (hφ.comp (continuous_add_const _)).locallyIntegrable)
      hψ.locallyIntegrable hχ'' hlim
  have h2 : Tendsto
      (fun k ↦ ∫ x, Real.log ‖T (x + a (κ k))‖ * levi (fun y ↦ k' (y - z)) x (v (κ k)))
      atTop (𝓝 (∫ x, Real.log ‖S x‖ * levi (fun y ↦ k' (y - z)) x v₀)) := by
    have hTk (k : ℕ) := hT.comp_add (a (κ k))
    exact tendsto_integral_mul_levi (u := fun k x ↦ Real.log ‖T (x + a (κ k))‖)
      (fun χ hχ w ↦ (hlT χ hχ w).comp hκ.tendsto_atTop)
      (fun k ↦ locallyIntegrable_log_norm (hTk k).differentiable (hTk k).exists_ne_zero)
      (locallyIntegrable_log_norm hS.differentiable hS.exists_ne_zero) hχ' hlim
  refine le_of_tendsto_of_tendsto' (h1.const_mul α) h2 fun k ↦ ?_
  rw [integral_comp_add_mul_levi φ,
    integral_comp_add_mul_levi (fun x ↦ Real.log ‖T x‖)]
  exact hv (κ k)

/-- The mass of a weight in a ball is at most slightly larger than its average over a smaller
ball. -/
private lemma leviMass_le_of_weight (hψ : IsWeight m M ψ) {r'' r r' : ℝ} (h0 : 0 < r'')
    (h1 : r'' < r) (h2 : r < r') {k'' : Cn n → ℝ} (hk'' : IsCutoff r'' r k'') (z : Cn n)
    {v : Cn n} (hv1 : ‖v‖ = 1) :
    0 ≤ ∫ x, ψ x * levi (fun y ↦ k'' (y - z)) x v ∧
      leviMass ψ z r' v ≤ ENNReal.ofReal ((∫ x, ψ x * levi (fun y ↦ k'' (y - z)) x v)
        * (1 + M / m * ((r' / r'') ^ (2 * n) - 1))) := by
  have hk3 : IsCutoff r'' r' k'' :=
    ⟨⟨hk''.isTest.contDiff, hk''.isTest.hasCompactSupport,
      hk''.isTest.tsupport_subset.trans (ball_subset_ball h2.le)⟩, hk''.mem_Icc, hk''.eq_one,
      hk''.circled⟩
  set P := ∫ x, ψ x * levi (fun y ↦ k'' (y - z)) x v
  have hPe : levi (avg k'' ψ) z v = P := levi_avg hk''.isTest.to_univ
    hψ.continuous.locallyIntegrable z v
  have hPm := hψ.levi_avg_mem hk''.isTest.to_univ (fun ζ ↦ (hk''.mem_Icc ζ).1) z v
  rw [hPe, hv1, one_pow, mul_one, mul_one, mem_Icc] at hPm
  have hr' : 0 < r' := (h0.trans h1).trans h2
  set V := volume.real (ball (0 : Cn n) r'')
  have hV : 0 < V := volume_real_ball_pos h0
  have hVk : V ≤ ∫ ζ, k'' ζ := hk''.integral_mem_Icc.1
  have hI : 0 < ∫ ζ, k'' ζ := hV.trans_le hVk
  have hM : 0 ≤ M := hψ.pos.le.trans (le_of_mul_le_mul_right (hPm.1.trans hPm.2) hI)
  have hVV : volume.real (ball (0 : Cn n) r') = (r' / r'') ^ (2 * n) * V := by
    simp only [V, volume_real_ball hr', volume_real_ball h0, finrank_real_of_complex,
      finrank_euclideanSpace_fin, div_pow]
    field_simp
  have hθ1 : 0 ≤ (r' / r'') ^ (2 * n) - 1 :=
    sub_nonneg.2 (one_le_pow₀ ((one_le_div h0).2 (h1.trans h2).le))
  refine ⟨(mul_nonneg hψ.pos.le hI.le).trans hPm.1,
    (hψ.leviMass_le_add h0 (h1.trans h2) hk3 z v).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h3 : M * V ≤ M / m * P := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hψ.pos, mul_assoc, mul_comm V]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hVk hψ.pos.le).trans hPm.1) hM
  have h4 := mul_le_mul_of_nonneg_right h3 hθ1
  rw [hPe, hv1, one_pow, mul_one, hVV]
  linear_combination h4

/-- The estimate of the density of the limit at one point and one scale. -/
private lemma le_density_of_weakLimit {m' M' : ℝ} (hφ : IsWeight m M φ)
    (hψ : IsWeight m' M' ψ) (hT : IsDefining T) (hS : IsDefining S) {a : ℕ → Cn n}
    (hlT : LeviTendsto (fun k z ↦ Real.log ‖T (z + a k)‖) (fun z ↦ Real.log ‖S z‖))
    (hlφ : LeviTendsto (fun k z ↦ φ (z + a k)) ψ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {r'' r r' : ℝ} (h0 : 0 < r'') (h1 : r'' < r) (h2 : r < r')
    (hθ : β * (1 + M' / m' * ((r' / r'') ^ (2 * n) - 1)) ≤ α)
    (h : ∀ w, ENNReal.ofReal α < density φ T w r) (z : Cn n) :
    ENNReal.ofReal β ≤ density ψ S z r' := by
  obtain ⟨k', hk'⟩ := exists_isCutoff n (h0.trans h1) h2
  obtain ⟨k'', hk''⟩ := exists_isCutoff n h0 h1
  obtain ⟨v, hv1, hv⟩ := exists_direction_limit hφ.continuous hψ.continuous hT hS hlT hlφ
    hα hk' hk''.isTest hk''.mem_Icc z h
  set P := ∫ x, ψ x * levi (fun y ↦ k'' (y - z)) x v
  obtain ⟨hP0, hmass⟩ := leviMass_le_of_weight hψ h0 h1 h2 hk'' z hv1
  have hlog : ENNReal.ofReal (∫ x, Real.log ‖S x‖ * levi (fun y ↦ k' (y - z)) x v)
      ≤ leviMass (fun x ↦ Real.log ‖S x‖) z r' v :=
    le_iSup_of_le (fun y ↦ k' (y - z))
      (le_iSup₂_of_le (hk'.isTest.comp_sub z) (fun x ↦ hk'.mem_Icc _) le_rfl)
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv1]; exact one_ne_zero)
  have hlow : leviMass ψ z r' v ≠ 0 := by
    refine (lt_of_lt_of_le ?_ (hψ.leviMass_mem z v r').1).ne'
    rw [hv1, one_pow, mul_one]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hψ.pos).ne'
      (measure_ball_pos volume z ((h0.trans h1).trans h2)).ne'
  refine le_iSup₂_of_le v hv0 ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl hlow) (Or.inl (hψ.leviMass_ne_top z v r'))]
  refine (mul_le_mul_right hmass _).trans (le_trans ?_ hlog)
  rw [← ENNReal.ofReal_mul hβ]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hv)
  have := mul_le_mul_of_nonneg_right hθ hP0
  linear_combination this

/-- **Lemma 6.5**: the lower density does not decrease in weak limits. -/
theorem lemma65 (hφ : IsWeight m M φ) (hT : IsDefining T) (h : IsWeakLimit φ T ψ S) :
    lowerDensity φ T ≤ lowerDensity ψ S := by
  obtain ⟨hS, ⟨m', M', hψ⟩, a, hlT, hlφ⟩ := h
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  obtain ⟨α, hcα, hα⟩ := exists_between hc
  have hαt : α ≠ ⊤ := ne_top_of_lt hα
  have hct : c ≠ ⊤ := ne_top_of_lt hcα
  have hlt : c.toReal < α.toReal := (ENNReal.toReal_lt_toReal hct hαt).2 hcα
  have hΛ : Tendsto (fun θ : ℝ ↦ c.toReal * (1 + M' / m' * (θ ^ (2 * n) - 1))) (𝓝[>] 1)
      (𝓝 c.toReal) := by
    have hcont : Continuous fun θ : ℝ ↦ c.toReal * (1 + M' / m' * (θ ^ (2 * n) - 1)) := by
      fun_prop
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, hθ, hθ1⟩ :=
    ((hΛ.eventually_le_const hlt).and self_mem_nhdsWithin).exists
  have hθ1' : 1 < θ := hθ1
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hα)
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop (max r₀ 1 * θ)] with r' hr'
  refine le_iInf fun z ↦ ?_
  set q := Real.sqrt θ with hq
  have hθ0 : 0 < θ := one_pos.trans hθ1'
  have hq1 : 1 < q := by rw [hq, Real.lt_sqrt zero_le_one, one_pow]; exact hθ1'
  have hqq : q * q = θ := Real.mul_self_sqrt hθ0.le
  have hr'0 : 0 < r' := lt_of_lt_of_le (by positivity) hr'
  have hmax : max r₀ 1 ≤ r' / θ := (le_div_iff₀ hθ0).2 hr'
  have h1 : r' / θ < r' / q := by
    refine div_lt_div_of_pos_left hr'0 (by positivity) ?_
    rw [← hqq]
    exact lt_mul_of_one_lt_left (by positivity) hq1
  have h2 : r' / q < r' := div_lt_self hr'0 hq1
  have hr : r₀ ≤ r' / q := (le_max_left _ _).trans (hmax.trans h1.le)
  rw [← ENNReal.ofReal_toReal hct]
  refine le_density_of_weakLimit hφ hψ hT hS hlT hlφ (ENNReal.toReal_nonneg (a := α))
    ENNReal.toReal_nonneg (div_pos hr'0 hθ0) h1 h2 ?_ (fun w ↦ ?_) z
  · rwa [div_div_cancel₀ hr'0.ne']
  · rw [ENNReal.ofReal_toReal hαt]
    exact (hr₀ _ hr).trans_le (iInf_le _ w)

/-- **Lemma 6.6** (Beurling): a uniformly flat `W` is sampling for `BF^∞_φ` if all the pairs of
`K*(W, φ)` are determining. -/
theorem lemma66 (hφ : IsWeight m M φ) (hT : IsDefining T) (hW : IsUniformlyFlat ε T)
    (h : ∀ ψ S, IsWeakLimit φ T ψ S → IsDetermining ψ S) : IsSampling φ ∞ T := by
  by_contra hns
  choose F a hF hF1 hFW hFa using fun k : ℕ ↦
    exists_small_on_zeroSet hns (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨κ₁, hκ₁, ψ, hψ, hψT, H, hH, hq⟩ := exists_weakLimit_weight hφ a
  obtain ⟨κ₂, hκ₂, S, hS, -, hST, -, hpts⟩ := exists_weakLimit_defining hT hW (a ∘ κ₁)
  set κ : ℕ → ℕ := κ₁ ∘ κ₂
  have hκ : StrictMono κ := hκ₁.comp hκ₂
  have hweak : IsWeakLimit φ T ψ S := ⟨hS, ⟨m, M, hψ⟩, a ∘ κ, hST,
    fun χ hχ v ↦ (hψT χ hχ v).comp hκ₂.tendsto_atTop⟩
  set q : ℕ → Cn n → ℝ := fun k z ↦ φ (z + a (κ k)) - (H (κ₂ k) z).re with hqdef
  have hqc (k : ℕ) : Continuous (q k) := (hφ.continuous.comp (continuous_add_const _)).sub
    (continuous_re.comp (hH _).continuous)
  have hqψ : TendstoLocallyUniformly q ψ atTop := fun u hu x ↦ by
    obtain ⟨t, ht, h⟩ := hq u hu x
    exact ⟨t, ht, hκ₂.tendsto_atTop.eventually h⟩
  have hG (k : ℕ) (z : Cn n) : ‖F (κ k) (z + a (κ k)) * cexp (-H (κ₂ k) z)‖
      = ‖F (κ k) (z + a (κ k))‖ * Real.exp (-φ (z + a (κ k))) * Real.exp (q k z) := by
    rw [norm_mul, Complex.norm_exp, neg_re, mul_assoc, ← Real.exp_add, hqdef]
    congr 2
    ring
  refine not_isDetermining_of_tendsto (F := fun k z ↦ F (κ k) (z + a (κ k)))
    (H := fun k ↦ H (κ₂ k)) (S := S) (d := fun k ↦ 1 / ((κ k : ℝ) + 1))
    (fun k ↦ (hF _).comp (differentiable_id.add_const _)) (fun k ↦ hH _) hqc hψ.continuous hqψ
    (fun k z ↦ ?_) (fun k ↦ ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hκ.tendsto_atTop) (fun w hw ↦ ?_)
    (h ψ S hweak)
  · rw [hG]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hF1 _ _)
  · rw [hG, zero_add, div_eq_inv_mul, inv_eq_one_div]
    exact mul_le_mul_of_nonneg_right (hFa _) (Real.exp_pos _).le
  · obtain ⟨b, hbm, hb⟩ := hpts w hw
    refine ⟨b, hb, hbm.mono fun k hk ↦ ?_⟩
    rw [hG, mul_comm (Real.exp (q k (b k)))]
    exact mul_le_mul_of_nonneg_right (hFW _ _ hk) (Real.exp_pos _).le

/-- **Lemma 6.7**, for uniformly flat `V`: if `D⁻_ψ(V) > 1`, then `(V, ψ)` is determining. Here it
is deduced from `theorem2`, whose proof does not use it; in the paper the order is the opposite. -/
theorem lemma67 (hψ : IsWeight m M ψ) (hS : IsDefining S) (hV : IsUniformlyFlat ε S)
    (hD : 1 < lowerDensity ψ S) : IsDetermining ψ S := by
  intro F hF h0 z
  obtain ⟨C, hC⟩ := theorem2 hψ hS hV hD (p := ∞) ENNReal.top_ne_zero
  have htr : traceNorm ψ ∞ S F = 0 := by
    rw [traceNorm, ite_eq_left rfl]
    refine nonpos_iff_eq_zero.1 (iSup₂_le fun w hw ↦ ?_)
    rw [h0 w hw, norm_zero, zero_mul, ENNReal.ofReal_zero]
  have h := (hC F hF).1
  rw [htr, mul_zero, fockNorm, ite_eq_left rfl, nonpos_iff_eq_zero, ENNReal.iSup_eq_zero] at h
  have hz := ENNReal.ofReal_eq_zero.1 (h z)
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left hz (Real.exp_pos _))

end FH
