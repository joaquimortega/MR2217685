/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Omitted.WeightGauge
public import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Lemma 6.4: weak limits of the translates of a weight

See `blueprint/M21_Omitted.md`, part A.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace FH

variable {n : ℕ}

/-- Locally uniform convergence of continuous functions implies the weak convergence of their Levi
forms. -/
private theorem leviTendsto_of_tendstoLocallyUniformly {u : ℕ → Cn n → ℝ} {u₀ : Cn n → ℝ}
    (hu : ∀ k, Continuous (u k)) (h : TendstoLocallyUniformly u u₀ atTop) : LeviTendsto u u₀ := by
  intro χ hχ v
  have hu₀ : Continuous u₀ := h.continuous (Eventually.of_forall hu).frequently
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le (by norm_cast)
  set g : Cn n → ℝ := fun x ↦ levi χ x v
  have hgc : Continuous g := continuous_levi hχ2 v
  have hgs : HasCompactSupport g := hasCompactSupport_levi_apply hχ.hasCompactSupport v
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  set I := ∫ x, ‖g x‖
  have _ : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  have hK : TendstoUniformlyOn u u₀ atTop (tsupport g) :=
    tendstoLocallyUniformly_iff_forall_isCompact.1 h _ hgs
  have hint {f : Cn n → ℝ} (hf : Continuous f) : Integrable fun x ↦ f x * g x :=
    (hf.mul hgc).integrable_of_hasCompactSupport hgs.mul_left
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hδ : 0 < ε / (I + 1) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hK _ hδ] with k hk
  change dist (∫ x, u k x * g x) (∫ x, u₀ x * g x) < ε
  rw [dist_eq_norm, ← integral_sub (hint (hu k)) (hint hu₀)]
  refine (norm_integral_le_of_norm_le (hgi.norm.const_mul (ε / (I + 1)))
    (ae_of_all _ fun x ↦ ?_)).trans_lt ?_
  · rw [← sub_mul, norm_mul]
    by_cases hx : x ∈ tsupport g
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [← dist_eq_norm, dist_comm]
      exact (hk x hx).le
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero, mul_zero]
  · rw [integral_const_mul, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one I) hε

/-- The integrals of a weight against `levi χ v` satisfy the bounds of the weight, also after a
translation. -/
private lemma integral_translate_mem {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) (a : Cn n)
    {χ : Cn n → ℝ} (hχ : IsTest univ χ) (h0 : ∀ z, 0 ≤ χ z) (v : Cn n) :
    ∫ z, φ (z + a) * levi χ z v ∈ Icc (m * ‖v‖ ^ 2 * ∫ z, χ z) (M * ‖v‖ ^ 2 * ∫ z, χ z) := by
  have hshift : ∫ z, φ (z + a) * levi χ z v = ∫ z, φ z * levi (fun y ↦ χ (y - a)) z v := by
    rw [← integral_add_right_eq_self (fun z ↦ φ z * levi (fun y ↦ χ (y - a)) z v) a]
    simp only [levi_comp_sub, add_sub_cancel_right]
  have ht := hχ.comp_sub_univ a
  have h1 := hφ.le_integral _ ht (fun x ↦ h0 _) v
  have h2 := hφ.integral_le _ ht (fun x ↦ h0 _) v
  rw [integral_sub_right_eq_self χ a] at h1 h2
  exact hshift ▸ ⟨h1, h2⟩

/-- The translates of a weight, minus the real parts of suitable entire functions, have a
subsequence that converges locally uniformly. -/
private lemma exists_subseq_gauge {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ)
    (a : ℕ → Cn n) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ ψ : Cn n → ℝ, ∃ H : ℕ → Cn n → ℂ,
      (∀ k, Differentiable ℂ (H k)) ∧
      TendstoLocallyUniformly (fun k z ↦ φ (z + a (κ k)) - (H k z).re) ψ atTop := by
  obtain ⟨C, d, hd0, h⟩ := exists_weight_gauge n m M
  choose H hH hbd hmod using fun k ↦ h φ hφ (a k)
  set q : ℕ → Cn n → ℝ := fun k z ↦ φ (z + a k) - (H k (z + a k)).re
  have hmem (k : ℕ) {z : Cn n} {R : ℝ} (hz : ‖z‖ < R) : z + a k ∈ ball (a k) R := by
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_right]
  have heq : EquicontinuousOn q univ := by
    intro x _
    rw [Metric.uniformity_basis_dist_le.equicontinuousWithinAt_iff_right]
    intro η hη
    set R := ‖x‖ + 1
    have hnear : ball x (min 1 (d R η)) ∈ 𝓝[univ] x := by
      rw [nhdsWithin_univ]
      exact ball_mem_nhds x (lt_min one_pos (hd0 R η hη))
    filter_upwards [hnear] with y hy k
    rw [mem_ball, lt_min_iff] at hy
    have hyR : ‖y‖ < R := by
      have := norm_le_norm_add_norm_sub' y x
      rw [← dist_eq_norm] at this
      linarith [hy.1]
    refine hmod k R η hη _ (hmem k (lt_add_one _)) _ (hmem k hyR) ?_
    rw [dist_add_right, dist_comm]
    exact hy.2
  have hbdd (x : Cn n) (_ : x ∈ (univ : Set (Cn n))) : ∃ Q, IsCompact Q ∧ ∀ k, q k x ∈ Q :=
    ⟨closedBall 0 (C (‖x‖ + 1)), isCompact_closedBall _ _, fun k ↦
      mem_closedBall_zero_iff.2 (hbd k _ _ (hmem k (lt_add_one _)))⟩
  obtain ⟨κ, hκ, ψ, -, hconv⟩ :=
    TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn isOpen_univ heq hbdd
  exact ⟨κ, hκ, ψ, fun k z ↦ H (κ k) (z + a (κ k)),
    fun k ↦ (hH (κ k)).comp (differentiable_id.add_const _),
    tendstoLocallyUniformlyOn_univ.1 hconv⟩

/-- The strong form of Lemma 6.4: up to pluriharmonic functions `Re H_k`, the translates converge
locally uniformly. -/
theorem exists_weakLimit_weight {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) (a : ℕ → Cn n) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ ψ : Cn n → ℝ, IsWeight m M ψ ∧
      LeviTendsto (fun k z ↦ φ (z + a (κ k))) ψ ∧
      ∃ H : ℕ → Cn n → ℂ, (∀ k, Differentiable ℂ (H k)) ∧
        TendstoLocallyUniformly (fun k z ↦ φ (z + a (κ k)) - (H k z).re) ψ atTop := by
  obtain ⟨κ, hκ, ψ, H, hH, hconv⟩ := exists_subseq_gauge hφ a
  have htr (k : ℕ) : Continuous fun z ↦ φ (z + a (κ k)) :=
    hφ.continuous.comp (continuous_id.add continuous_const)
  have hre (k : ℕ) : Continuous fun z ↦ (H k z).re := continuous_re.comp (hH k).continuous
  have hqc (k : ℕ) : Continuous fun z ↦ φ (z + a (κ k)) - (H k z).re := (htr k).sub (hre k)
  have hψ : Continuous ψ := hconv.continuous (Eventually.of_forall hqc).frequently
  have hlim : LeviTendsto (fun k z ↦ φ (z + a (κ k))) ψ := by
    intro χ hχ v
    refine (leviTendsto_of_tendstoLocallyUniformly hqc hconv χ hχ v).congr fun k ↦ ?_
    simp_rw [sub_mul]
    rw [integral_sub (integrable_mul_levi (htr k).locallyIntegrable hχ v)
      (integrable_mul_levi (hre k).locallyIntegrable hχ v), integral_re_mul_levi (hH k) hχ,
      sub_zero]
  refine ⟨κ, hκ, ψ, ⟨hψ, hφ.pos, fun χ hχ h0 v ↦ ?_, fun χ hχ h0 v ↦ ?_⟩, hlim, H, hH, hconv⟩
  · exact ge_of_tendsto' (hlim χ hχ v) fun k ↦ (integral_translate_mem hφ _ hχ h0 v).1
  · exact le_of_tendsto' (hlim χ hχ v) fun k ↦ (integral_translate_mem hφ _ hχ h0 v).2

/-- **Lemma 6.4**: every sequence of translates of a weight has a subsequence that converges weakly
to a weight with the same bounds. -/
theorem lemma64 {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) (a : ℕ → Cn n) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ ψ : Cn n → ℝ, IsWeight m M ψ ∧
      LeviTendsto (fun k z ↦ φ (z + a (κ k))) ψ := by
  obtain ⟨κ, hκ, ψ, hψ, h, -⟩ := exists_weakLimit_weight hφ a
  exact ⟨κ, hκ, ψ, hψ, h⟩

end FH
