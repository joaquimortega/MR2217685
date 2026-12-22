# M14 LocalExtension (Proposition 5.1)
Depends on: M07, M08. `n = 0` trivial. `n = m+1`, `ρ₀ = min(ε/16, 1/4)`, `ρ = ρ₀/2` (so all the bounds of the statement hold).

Chart `(A,γ)` of size `ρ₀` at `w`. For `z = w + A(x,y)` let `π(z) = w + A(x,γ(x))`; holomorphic on `{‖x‖ < ρ₀} ⊃ B(w,ρ)`; `π(z) ∈ W`, `‖π(z) - w‖ ≤ ‖x‖ + |γ(x)| ≤ (5/4)ρ₀ < 1/2`. For `z ∈ W ∩ B(w,ρ)`: `|y| < ρ₀`, so `y = γ(x)` and `π(z) = z`.
Let `H` be the gauge of `φ` on `B(w,1)` (`exists_gauge`, constant `C₀`). Put `F(z) = f(π(z)) e^{H(z) - H(π(z))}` on `B(w,ρ)`.
* Holomorphic: near `π(z₀) ∈ W`, `f` is the restriction to `W` of an analytic `F₀`, and `π(z) ∈ W`, so `f∘π = F₀∘π` near `z₀`.
* `F = f` on `W ∩ B(w,ρ)`.
* `|F(z)|e^{-φ(z)} = |f(πz)| e^{Re H(z) - φ(z)} e^{-Re H(πz)} ≤ |f(πz)|e^{-φ(πz)} e^{2C₀} ≤ e^{2C₀}B`. (`B ≥ 0` since `w` itself is an admissible `w'`.)

## Implementation notes
As above, with `C = e^{2C₀}` and `ρ = min(ε/16, 1/4)/2`; the chart case is the private lemma `exists_local_extension_chart`.
