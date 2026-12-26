# M06 Twisted — localised estimates of the canonical solution
Depends on: M05. Replaces "a Theorem of Berndtsson [Ber-97, Ber-01]" (p. 95) and the missing case `1 ≤ p < 2` (p. 96).

Let `H = L²(e^{-φ})`, `A ⊂ H` the subspace of (classes of) entire functions. It is closed: if `hⱼ → h` in `H` then `hⱼ → h` in `L¹_loc`, so `h` satisfies the weak equation of M03(2).
1. **Canonical solution.** Let `u₁` be the solution of `hormander`, `u = u₁ - P u₁`, `P` the orthogonal projection on `A`. `P u₁` has an entire representative, so `u` is smooth, `∂̄u = g`, `u ∈ H` and `∫ u h̄ e^{-φ} = 0` for every entire `h ∈ H`.
2. **Weight.** `q(z) = √(1 + ‖z - z₀‖²)`, `η = κ q`. `q` is smooth. With `s = ‖z-z₀‖²`, `q = (1+s)^{1/2}`: `levi q = ½ q⁻¹ ‖v‖² - ¼ q⁻³ |⟨v, z-z₀⟩|² ∈ [0, ‖v‖²]`, and `‖∂̄q‖ = ‖z-z₀‖/(2q) ≤ 1/2`.
   Take `κ = min(c/2, √c/2, 1)`. The weight `ψ = φ - η` satisfies `levi ψ ≥ (c/2)‖v‖²`.
3. Put `U = u e^{-η}`. `∫|U|²e^{-ψ} = ∫|u|²e^{-φ-η} < ∞`. For entire `h` with `∫|h|²e^{-ψ} < ∞` we have `h ∈ H` (`ψ ≤ φ`) and `∫ U h̄ e^{-ψ} = ∫ u h̄ e^{-φ} = 0`. `G := ∂̄U = (g - u ∂̄η)e^{-η}` is smooth, closed, and in `L²(e^{-ψ})`. Let `V` be the solution of `∂̄V = G`
   given by `hormander` for `ψ`, `c/2`. `U - V` is entire and in `L²(e^{-ψ})`, so `U ⊥ U - V` and `‖U‖ ≤ ‖V‖`. Hence `∫|u|²e^{-φ-η} ≤ (2/c)∫|g - u∂̄η|²e^{-φ-η} ≤ (4/c)∫|g|²e^{-φ-η} + (4/c)(κ²/4)∫|u|²e^{-φ-η}`, and `(4/c)(κ²/4) ≤ 1/4`. Subtract the last term (finite):
   `C = 16/(3c)`. Since `u` does not depend on `z₀`, this is the statement.

## Implementation notes
* The subspace of the classes `h e^{-φ/2}`, `h` entire, lives in unweighted `L²` as the orthogonal complement of the functions
  `conj (∂̄χ / e^{-φ/2})` (`exists_entire_subspace`), so it is closed by construction and Weyl's lemma identifies its elements.
* The constants are `κ = min c (√c / 2)` and `C = 16/(3c)`; the only bound on the weight used is `levi q ≤ ‖v‖²/2` (`sqrt_weight`).
* `exists_canonical_localized_solution` also states the orthogonality to the entire functions, and `canonical_solution_unique` the uniqueness; `exists_localized_solution` follows from it. M21 uses them for the linearity of the projection.
