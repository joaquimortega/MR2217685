/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Sequences.Lattice

/-!
# The sequence of the example of NOTEBOOK N-35

Each point `γ` of the lattice `sℤ[i]` is replaced by `ν γ ≤ 2N` points at its right, in steps of
`s / (2N)`. See `blueprint/M21_Omitted.md`, part E.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public noncomputable section

namespace FH

/-- The `j`-th point of the sequence near the point `γ` of the lattice. -/
private def examplePoint (s : ℝ) (N : ℕ) (p : ℂ × ℕ) : ℂ := p.1 + (s * p.2 / (2 * N) : ℝ)

private theorem dist_examplePoint_le {s : ℝ} (hs : 0 < s) {N j : ℕ} (hN : 0 < N)
    (hj : j < 2 * N) (γ : ℂ) : dist (examplePoint s N (γ, j)) γ ≤ s := by
  have hN' : (0 : ℝ) < 2 * N := by positivity
  rw [examplePoint, dist_self_add_left, Complex.norm_of_nonneg (by positivity),
    div_le_iff₀ hN']
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) hs.le

/-- The points near the lattice points are points of a finer lattice. -/
private theorem examplePoint_mem_lattice {s : ℝ} {N : ℕ} (hN : 0 < N) {γ : ℂ} (hγ : γ ∈ lattice s)
    (j : ℕ) : examplePoint s N (γ, j) ∈ lattice (s / (2 * N)) := by
  obtain ⟨⟨k, l⟩, rfl⟩ := hγ
  have hN' : (N : ℝ) ≠ 0 := by positivity
  refine ⟨(2 * N * k + j, 2 * N * l), Complex.ext ?_ ?_⟩
  · simp only [examplePoint, add_re, ofReal_re]
    push_cast
    field_simp
  · simp only [examplePoint, add_im, ofReal_im, add_zero]
    push_cast
    field_simp

private theorem injOn_examplePoint {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 0 < N) :
    InjOn (examplePoint s N) {p | p.1 ∈ lattice s ∧ p.2 < 2 * N} := by
  rintro ⟨γ, j⟩ ⟨⟨⟨k, l⟩, rfl⟩, hj⟩ ⟨γ', j'⟩ ⟨⟨⟨k', l'⟩, rfl⟩, hj'⟩ h
  have : (0 : ℝ) < 2 * N := by positivity
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [examplePoint, add_re, add_im, ofReal_re, ofReal_im, add_zero] at hre him
  have hl : l = l' := by exact_mod_cast mul_left_cancel₀ hs.ne' him
  have e : ((2 * N * k + j : ℤ) : ℝ) = (2 * N * k' + j' : ℤ) := by
    have h1 := congrArg (fun t ↦ t * (2 * N) / s) hre
    have key (a b : ℝ) : (s * a + s * b / (2 * N)) * (2 * N) / s = 2 * N * a + b := by
      field_simp
    simp only [key] at h1
    exact_mod_cast h1
  have e' : 2 * (N : ℤ) * k + j = 2 * N * k' + j' := by exact_mod_cast e
  have hjj : (j : ℤ) = j' := by
    have h1 := congrArg (· % (2 * (N : ℤ))) e'
    simp only [Int.mul_add_emod_self_left] at h1
    rwa [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj')] at h1
  have hk : k = k' := by
    have h2 : 2 * (N : ℤ) * k = 2 * N * k' := by linear_combination e' - hjj
    exact mul_left_cancel₀ (by positivity) h2
  have hj2 : j = j' := by exact_mod_cast hjj
  rw [hk, hl, hj2]

/-- The points of the sequence near the lattice points in the finite set `F`. -/
private def exampleFibres (s : ℝ) (N : ℕ) (ν : ℂ → ℕ) (F : Finset ℂ) : Finset ℂ :=
  (F.sigma fun γ ↦ Finset.range (ν γ)).image fun p ↦ examplePoint s N (p.1, p.2)

private theorem card_exampleFibres {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 0 < N) {ν : ℂ → ℕ}
    (hν : ∀ γ, ν γ ≤ 2 * N) {F : Finset ℂ} (hF : ∀ γ ∈ F, γ ∈ lattice s) :
    (exampleFibres s N ν F).card = ∑ γ ∈ F, ν γ := by
  rw [exampleFibres, Finset.card_image_of_injOn, Finset.card_sigma]
  · simp only [Finset.card_range]
  rintro ⟨γ, j⟩ h ⟨γ', j'⟩ h' e
  rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h h'
  have := injOn_examplePoint hs hN (x₁ := (γ, j)) ⟨hF _ h.1, h.2.trans_le (hν _)⟩
    (x₂ := (γ', j')) ⟨hF _ h'.1, h'.2.trans_le (hν _)⟩ e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
  rfl

/-- The set of the points near all the points of the lattice. -/
private def examplePoints (s : ℝ) (N : ℕ) (ν : ℂ → ℕ) : Set ℂ :=
  {w | ∃ γ ∈ lattice s, ∃ j < ν γ, w = examplePoint s N (γ, j)}

private theorem isSeparated_examplePoints {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 0 < N)
    (ν : ℂ → ℕ) : IsSeparated (s / (2 * N)) (examplePoints s N ν) := by
  have hsN : 0 < s / (2 * N) := by positivity
  refine ⟨hsN, fun a ⟨γ, hγ, j, _, ha⟩ b ⟨γ', hγ', j', _, hb⟩ hab ↦ ?_⟩
  exact dist_le_of_mem_lattice hsN a (ha ▸ examplePoint_mem_lattice hN hγ j) b
    (hb ▸ examplePoint_mem_lattice hN hγ' j') hab

private theorem le_count_examplePoints {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 0 < N) {ν : ℂ → ℕ}
    (hν : ∀ γ, ν γ ≤ 2 * N) (z : ℂ) (r : ℝ) (hr : 2 * s ≤ r) (n : ℕ)
    (hn : ∀ γ ∈ lattice s ∩ ball z (r - s), n ≤ ν γ) :
    n * (Real.pi * (r - 2 * s) ^ 2) ≤ s ^ 2 * count (examplePoints s N ν) z r := by
  set Γ := examplePoints s N ν
  have hfin : (Γ ∩ ball z r).Finite :=
    ((isSeparated_examplePoints hs hN ν).finite_inter (isCompact_closedBall z r)).subset
      (inter_subset_inter_right _ ball_subset_closedBall)
  have hF := finite_lattice_inter_ball hs z (r - s)
  have hsub : ↑(exampleFibres s N ν hF.toFinset) ⊆ Γ ∩ ball z r := by
    intro w hw
    rw [exampleFibres, Finset.coe_image] at hw
    obtain ⟨⟨γ, j⟩, h, rfl⟩ := hw
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, hF.mem_toFinset] at h
    refine ⟨⟨γ, h.1.1, j, h.2, rfl⟩, ?_⟩
    have h1 := dist_examplePoint_le hs hN (h.2.trans_le (hν _)) γ
    have h2 := mem_ball.1 h.1.2
    have := dist_triangle (examplePoint s N (γ, j)) γ z
    rw [mem_ball]
    linarith
  have hcard : (lattice s ∩ ball z (r - s)).ncard * n ≤ (Γ ∩ ball z r).ncard := by
    refine le_trans ?_ (ncard_le_ncard hsub hfin)
    rw [ncard_coe_finset, card_exampleFibres hs hN hν fun γ h ↦ (hF.mem_toFinset.1 h).1,
      ncard_eq_toFinset_card _ hF, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun γ h ↦ hn γ (hF.mem_toFinset.1 h)
  have h1 := le_ncard_lattice (a := s) (r := r - s) hs (by linarith) z
  rw [show r - s - s = r - 2 * s by ring] at h1
  have h2 : ((lattice s ∩ ball z (r - s)).ncard : ℝ) * n ≤ (Γ ∩ ball z r).ncard := by
    exact_mod_cast hcard
  rw [count]
  refine (mul_le_mul_of_nonneg_left h1 n.cast_nonneg).trans ?_
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h2 (sq_nonneg s))
  ring

private theorem count_examplePoints_le {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 0 < N) {ν : ℂ → ℕ}
    (hν : ∀ γ, ν γ ≤ 2 * N) (z : ℂ) (r : ℝ) (hr : 0 ≤ r) (n : ℕ)
    (hn : ∀ γ ∈ lattice s ∩ ball z (r + s), ν γ ≤ n) :
    s ^ 2 * count (examplePoints s N ν) z r ≤ n * (Real.pi * (r + 2 * s) ^ 2) := by
  set Γ := examplePoints s N ν
  have hF := finite_lattice_inter_ball hs z (r + s)
  have hsub : Γ ∩ ball z r ⊆ ↑(exampleFibres s N ν hF.toFinset) := by
    rintro w ⟨⟨γ, hγ, j, hj, rfl⟩, hw⟩
    rw [exampleFibres, Finset.coe_image]
    refine ⟨⟨γ, j⟩, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, hF.mem_toFinset]
    refine ⟨⟨hγ, ?_⟩, hj⟩
    have h1 := dist_examplePoint_le hs hN (hj.trans_le (hν _)) γ
    have h2 := mem_ball.1 hw
    have := dist_triangle γ (examplePoint s N (γ, j)) z
    rw [dist_comm γ (examplePoint s N (γ, j))] at this
    rw [mem_ball]
    linarith
  have hcard : (Γ ∩ ball z r).ncard ≤ (lattice s ∩ ball z (r + s)).ncard * n := by
    refine (ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [ncard_coe_finset, card_exampleFibres hs hN hν fun γ h ↦ (hF.mem_toFinset.1 h).1,
      ncard_eq_toFinset_card _ hF, ← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun γ h ↦ hn γ (hF.mem_toFinset.1 h)
  have h1 := ncard_lattice_le (a := s) (r := r + s) hs (by linarith) z
  rw [show r + s + s = r + 2 * s by ring] at h1
  have h2 : ((Γ ∩ ball z r).ncard : ℝ) ≤ (lattice s ∩ ball z (r + s)).ncard * n := by
    exact_mod_cast hcard
  rw [count]
  refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg s)).trans ?_
  rw [← mul_assoc, mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_right h1 n.cast_nonneg

/-- A separated set with a prescribed number `ν γ ≤ 2N` of points near each point `γ` of the lattice
`sℤ[i]`, with the lower and upper bounds for the number of its points in a disc. -/
theorem exists_example_points {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 0 < N) (ν : ℂ → ℕ)
    (hν : ∀ γ, ν γ ≤ 2 * N) :
    ∃ Γ : Set ℂ, IsSeparated (s / (2 * N)) Γ ∧
      (∀ (z : ℂ) (r : ℝ), 2 * s ≤ r → ∀ n : ℕ, (∀ γ ∈ lattice s ∩ ball z (r - s), n ≤ ν γ) →
        n * (Real.pi * (r - 2 * s) ^ 2) ≤ s ^ 2 * count Γ z r) ∧
      (∀ (z : ℂ) (r : ℝ), 0 ≤ r → ∀ n : ℕ, (∀ γ ∈ lattice s ∩ ball z (r + s), ν γ ≤ n) →
        s ^ 2 * count Γ z r ≤ n * (Real.pi * (r + 2 * s) ^ 2)) :=
  ⟨examplePoints s N ν, isSeparated_examplePoints hs hN ν, le_count_examplePoints hs hN hν,
    count_examplePoints_le hs hN hν⟩

end FH
