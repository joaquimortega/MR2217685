# Blueprint: Interpolation and sampling hypersurfaces for the Bargmann-Fock space (MR2217685)

Paper: `literature/2006MathAnnalen.pdf` (authoritative, pp. 79–107); `literature/osv17.tex` is an earlier version.
Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, Tau Ceti `b1f62893` (`.lake/packages/TauCeti`; search it first). Namespace `FH`.

## 1. Scope
Theorems 1 and 2 without any hypothesis taken from the literature and for all `0 < p ≤ ∞` (the paper leaves `1 ≤ p < 2` in Theorem 1
modulo an estimate for `∂̄`); Theorems 3 and 4 with corrected constants and uniform hypotheses; Propositions 3.1 (its set-theoretic part), 3.2, 5.1, Lemma 4.2,
inequality (8), Corollary 6.2; Hörmander's theorem on `ℂⁿ` for smooth weights, with a localised form valid for all `p`.
M21 has the results that the proofs of Theorems 1–4 do not use: Lemmas 6.3–6.10 (weak limits, Beurling's lemma), the Lelong–Poincaré formula with the area of `W`,
formula (3) and Proposition 4.1, the Claim of p. 104 (without the necessity part of [OS-98]), and the example of N-35.
Not formalised: see the list in `../README.md`.

## 2. Route, and where it differs from the paper
* **Averages.** `k` is a smooth radial cut-off, equal to `1` on `B(0, r₁)` and supported in `B(0, r₂)`, with `r₁, r₂` close to `r`.
  `φ' = k*φ/∫k` and `L = k*log|T|/∫k` are smooth, and `D⁺ < 1` gives `√-1∂∂̄(φ' - L) ≥ c ω`.
* **Singularity.** `s = log|T| - L ≤ 0`, and `s ≥ -C` away from `W`, from an `L¹` bound and the sub-mean value property. No Newton potential.
* **Division by `T`.** The smooth extension `F` of `f` satisfies `∂̄F = T g` with `g` smooth. We solve `∂̄u = g` for the *smooth* weight `φ' - L` and
  take `F - T u`. This is the paper's `L²` problem for the singular weight `φ' + s`, but the solution vanishes on `W` trivially, and only
  smooth weights with two-sided bounds appear.
* **All `p`.** If `u` is the canonical solution for the weight `φ`, then `u e^{-η}` is the canonical one for `φ - η`. With `η = κ⟨z - z₀⟩` this gives
  estimates with weight `e^{-κ|z - z₀|}` around every `z₀`, hence a pointwise bound, hence all `p`. It replaces Berndtsson's theorem.
* **Sampling.** Lemma 6.7 in the paper has a gap (the good direction `v` depends on the ball and `Υ_W(v,v)` averages over all parallel lines, not
  over the line through one point). We use the maximum principle: a function whose Levi form is positive in *some* direction at each point
  has no local maximum. Applied on a large ball to `k*log|Q| - k*φ - δ|z - z₀|²`, where `Q = F - E` and `E` is the extension of `F|_W` given by
  Theorem 1 for the weight `φ + N|z - z₀|²`, it gives the sampling inequality for `p = ∞` with explicit dependence, without weak limits.
* **From `p = ∞` to `p < ∞`.** As in Lemma 6.9, multiply by `e^{2ε⟨z, w⟩ - ε|z|²}`, but directly on `W`: no sequence, no duality.

## 3. Modules
| Module | File | Content | Depends |
|---|---|---|---|
| M00 | Defs | definitions | – |
| M01 | Levi | Levi form, sub-mean value inequalities | – |
| M02 | LogNorm | `log|F|` | M01 |
| M03 | WeaklyHolomorphic | Weyl's lemma, closed forms | – |
| M04 | BasicEstimate | Morrey–Kohn–Hörmander identity | M01, M03 |
| M05 | Hormander | Hörmander's theorem | M04 |
| M06 | Twisted | localised estimate of the canonical solution | M05 |
| M07 | Gauge | local holomorphic gauges | M05 |
| M08 | Flat | tubes and uniform graphs | – |
| M09 | Division | `Q = T q`; `1/|T|²` not integrable | M08 |
| M10 | Area | area bounds, inequality (8), Cor. 6.2 | M01, M08 |
| M10b | Norms | comparison of norms and weights | M11 |
| M11 | Kernel | averages and masses | M02 |
| M12 | FlatMass | mass of `[W]`, the singularity | M11, M09 |
| M13 | RegularPair | the density hypotheses | M12, M10b |
| M14 | LocalExtension | Prop. 5.1 | M07, M08 |
| M15 | Patching | smooth extension | M14, M13, M03 |
| M16 | Interpolation | Theorem 1 | M15, M06, M10 |
| M17 | MaximumPrinciple | sampling, `p = ∞` | M16 |
| M18 | Sampling | Theorem 2 | M17 |
| M19 | Lines | parallel lines, sequences in `ℂ` | M18 |
| M20 | Sequences | Theorems 3, 4 | M19 |
| M21 | Omitted | Lemmas 6.3–6.10, Prop. 4.1, the Claim of p. 104, the example of N-35 (`M21_Omitted.md`) | M10, M18, M19, M20 |

The statement in the Lean file is the binding one. All main estimates have the form "for all parameters there is a constant such that for all data",
because Theorems 2–4 use the uniformity. For `n = 0` every defining function has empty zero set (`fderiv` is `0`), so that case is trivial; most geometric
modules start with `n = m + 1`.
