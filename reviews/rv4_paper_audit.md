# Audit of Ortega-Cerdà, Schuster, Varolin, Math. Ann. 335 (2006), 79-107

Source: `literature/2006MathAnnalen.pdf`, all 29 pages. Page numbers are the printed ones. `l.` counts text lines approximately; displays are named by position.
Numerical checks: `scratch/rv4/constants.py`, `scratch/rv4/fixed_direction.py`. The proofs below are pen-and-paper; none has been formalised.

Conventions: omega = i ddbar|z|^2, so omega^n = n! 2^n dV (dV = Lebesgue), and i ddbar log|T| = pi [W] (Lelong-Poincaré; the paper uses this correctly in (3), p. 88).
"Reach form" of condition (F): the normal exponential map is a diffeomorphism from the open eps_o-disc normal bundle onto N, with foot point = nearest point. Then every open ball of radius eps_o tangent to W misses W, so
(R) dist(q-p, T_pW) <= |q-p|^2/(2 eps_o) for p, q in W.

Classes: error (false as printed), gap (true or plausible, argument insufficient), constant, typo, clarification, simplification.

## 1. Verdict on the main results

- **Theorem 1, 2 <= p <= infinity**: stands. The proof needs the repairs A15, A17, A18, A20 (all local).
- **Theorem 1, 1 <= p < 2**: conditional in the paper; A21 gives a route that seems to remove the condition (sketch).
- **Theorem 2**: stands, but the printed proof of its key Lemma 6.7 is invalid (A28). A short different proof is given there. A24, A25 and A33 also need correcting.
- **Theorem 3**: false as printed (A37). True with uniform hypotheses.
- **Theorem 4**: false as printed, for two independent reasons (A36, A37); its proof has a further gap (A38).
- **Remark on polynomial graphs, p. 87**: false for n >= 3 (A10).

## 2. Findings in page order

### Section 1

**A1. p. 80, Remark, l. 2-3 and display "Upsilon_W = Theta_W * 1_B/Vol". Constant.**
With Theta_W the current of integration, i ddbar log|T| = pi Theta_W, so Upsilon_W = **pi** Theta_W * 1_B/Vol(B). Likewise "the trace of Upsilon_W is precisely the average area" is only true up to a factor: trace = (pi/2) Area/Vol in Lebesgue normalisation. The *definition* of Upsilon_W is the right one: for n=1, phi=|z|^2, D=1 corresponds to density 2/pi, the known critical value for e^{-p|z|^2}. Correction: insert pi; "is, up to a constant factor, the average area". The same pi is missing at A12 and A26.

**A2. p. 80, definitions of Upsilon_W and phi_r. Clarification.** Vol(B(z,r)) must be the omega^n-volume in Upsilon_W (the integral is against omega^n); in phi_r the convolution must use the same measure as Vol. M in (ii) depends on phi as well as on p, W.

**A3. p. 81, paragraph after Theorem 2. Typo.** "correponds" -> "corresponds"; "(which may depend on the point p)" -> "the point z" (p is the exponent). It depends on r too. This sentence contradicts what the proof of Lemma 6.7 assumes (A28).

**A4. p. 79 "contants"; p. 82 "intergration". Typo.** Also there is no Section 2: numbering jumps from 1 to 3. (The TeX has an unnumbered introduction followed by `\addtocounter{section}1`; the counter shift was left in when the introduction became numbered.)

### Section 3

**A5. p. 83, condition (F) and Remark. Clarification.** "N is diffeomorphic to a neighbourhood of the zero section" is too weak read literally: the diffeomorphism must be the normal exponential map on the eps_o-disc bundle. The unique nearest point is required for p in the boundary of N; what is used is uniqueness for every p in N. Correction: state the reach form above.

**A6. p. 83-84, proof of Proposition 3.1. Gap.** (i) The points are taken on the boundary of N, but the claim is about N_eps for all eps <= eps_o. (ii) "Thus the points z_o + e^{i theta}(p_o - z_o) all minimize the distance": orthogonality of the complex line does not give this; one needs that every normal vector of length < eps_o at z_o has z_o as nearest point, i.e. the reach property (Federer, Curvature measures, Thm 4.8). (iii) "It is now clear that the map is a diffeomorphism" is the assumption, not a consequence. With A5 the proposition is immediate, because conj(dT) spans the normal line. Also "minimize the distance from the boundary of N to z_o" should be "have z_o as nearest point of W".

**A7. p. 84-85, proof of Proposition 3.2(A). Gap; the statement is true.**
 - "The straight line containing the entry and exit points of W~ is a vertical secant, which we can translate until it becomes tangent" is not an argument in real codimension 2, and nothing makes that line vertical.
 - "The normal to the point of vertical tangency ... must meet the disk {0} x D" is true for n = 2 only. For n >= 3 the normal at (x,y) is (nu,0) with nu in C^{n-1}, and the line (x + zeta nu, y) meets {0} x C only if x is parallel to nu.
 
 Replacement proof. By (R) at 0, a point (x,y) of W with |x|,|y| < eps_o satisfies |y| <= eps_o - sqrt(eps_o^2-|x|^2) <= |x|^2/eps_o, hence |(x,y)|^2 <= 2 eps_o|y| < 2 eps_o^2. The angle between T_0W and T_qW is at most 2 arcsin(|q|/(2 eps_o)) < pi/2 (Boissonnat-Lieutier-Wintraecken), so T_qW contains no vertical vector and the projection W∩A -> B is a local biholomorphism. It is proper by the bound on |y|, hence a covering of the ball B, and over x=0 there is only the point 0. So it has one sheet.
 This also gives the better bound |f(x)| <= eps_o - sqrt(eps_o^2-|x|^2).

**A8. p. 84, statement (A). Typo.** T_{W,w} is treated as centred at the origin (D_W) and at w ("T ∩ B(w,eps)", "f(w+x)"), and as f(x) in the proof.

**A9. p. 85-87, proof of Proposition 3.2(B). Constants and small gaps; the statement is true.**
 - p. 85, dV(x,t) = (i^n/(n! 2^n)) dx_1 ^ ...: the n! is wrong. dV = (i/2)^n dx_1 ^ dx̄_1 ^ ... ^ dt ^ dt̄; n! belongs with omega^n = n! 2^n dV. Constant.
 - p. 85, the integral over |t| < alpha eps_o is not over S_delta, whose t-range is |t| < alpha eps_o/|(-conj df,1)|. Clarification (harmless as delta -> 0).
 - p. 86, "|f_ij(0)|^2 <= 9/eps_o^2, by simple estimates applied to" the difference quotient. That quotient gives 4/eps_o for i != j and 6/eps_o for i = j, i.e. squares 16 and 36, not 9. The bound itself is true: |x^T H x|/2 <= |x|^2/eps_o gives ||H|| <= 2/eps_o, so the square is <= 4/eps_o^2. Constant.
 - p. 87, last display: Vol(N ∩ B(z,R)) >= C eps_o^2 Area(W ∩ B(z,R)) does not follow, since the slabs over W ∩ B(z,R) lie in B(z,R+alpha eps_o). Replace the middle term by Vol(N ∩ B(z,R+alpha eps_o)). Gap, trivial to repair.
 - p. 87, "form some C_o" -> "for some". Typo.
 The Jacobian matrix on p. 86 was recomputed and is correct.

**A10. p. 87, Remark: "the graph of any polynomial in (n-1)-variables is a uniformly flat hypersurface". ERROR for n >= 3.**
 Counterexample (n=3): y = x_1^2 x_2. At p = (0,k,0) the gradient is 0, so T_pW = {y=0}. The point q = (h,k,kh^2) is in W, dist(q-p,T_p) = k|h|^2 and |q-p|^2 = |h|^2 + k^2|h|^4. (R) as h -> 0 forces k <= 1/(2 eps_o) for every k. Proposition 3.2(A) is violated in the same way.
 Correction: "any polynomial in one variable (n=2), and any polynomial of degree at most 2". For degree 2, |Q(h)| <= C|h|^2 gives (R) with a uniform constant. For one variable, (R) follows by separating |h| <= c|x| and |h| >= c|x|.

### Section 4

**A11. p. 87, first paragraph. Clarification.** "For the sampling problem, one must smooth out this weight near W": nothing of the kind is done in Section 6. Delete. Also c(n) = 1/(pi^n 2^n (n-1)) is correct for n >= 2 (checked), but meaningless for n = 1, where G = (1/pi) log|z-zeta|.

**A12. p. 88, Proposition 4.1, second display. Constant.** i ddbar s_r = **pi**(Theta_W - Theta_W * 1_B/Vol).

**A13. p. 89, proof of Proposition 4.1, lines 3 and 4 of the display. Constant.** "1/(4V(r))" should be "1/(4nV(r))", twice: i ddbar u ^ omega^{n-1} = (1/(4n)) Delta u omega^n. As printed the final line would have a factor n. The cutoff alpha(R^{-2}|zeta-z|^2) and "letting R -> infinity" are unnecessary, Gamma_r(z,.) already having compact support. Simplification.

**A14. p. 89-90, proof of Lemma 4.2(b). Simplification plus gap.** The bound D_r and the whole estimate of I_r are not needed: G <= 0, so in (3) the second term, -(pi/V)∫∫G, is >= 0 and can be dropped from a lower bound. What is needed, and not mentioned, is the area bound:
 s_r(z) >= pi∫_{W_{z,r}} G >= -pi c(n) eps^{2-2n} C_r, by Proposition 3.2(B).
 In the superfluous part: rho = r-|zeta| should be r-|z-zeta|; I_r is defined over B(z,r+1) but then split over B(z,r).

### Section 5

**A15. p. 91-92, radii in Proposition 5.1 and its use. Gap, easy.** Proposition 5.1 extends to B(w,eps); p. 92 uses the extension on B_i = B(w_i, 3eps/2). Not covered as stated. The same proof does give it: with |g(x)| <= |x|^2/(2 eps) and |z'| < 3eps/2, |(z',g(z'))| <= 1.875 eps < 2 eps, so B(w,3eps/2) is contained in Q_eps. Correction: state the proposition for B(w,3eps/2).

**A16. p. 90-92, typos and clarifications.**
 - p. 90 (4) and the next display: "≃ Id" -> "≃ omega"; "rahter" -> "rather". From here on phi stands for phi_r (p. 93-95 write phi).
 - p. 91: "g(x - z')" in pi(z) -> "g(z' - w')"; g is defined only on a ball, not on C^{n-1}; "For any 0 < p <= infinity" repeats the hypothesis; "should replaced" -> "should be replaced". Q_eps lies in B(w,3eps) only because pi is restricted to B(w,2eps).
 - p. 92: B_0 = C^n \ N_{eps/2}(W) is closed, not open: remove the closure of N_{eps/2}. "supp phi_i ∈ B_i" -> "⊂". "Lemma 5.1" -> "Proposition 5.1". Redundant index in the display for the cover. eps_0 versus eps_o. "universal" constant depends on W, phi, p, eps, r.
 - p. 92, Lemma 5.2: only the upper bound on |Delta phi| is used.

**A17. p. 94, proof of Lemma 5.3, first inequality of the second display. ERROR (repairable).**
 Printed: ∫_{B_i∩B_j}|G_ij|^p e^{-p(phi+s_r)} <~ the same over (B_i∩B_j)\N_{eps/2}(W), from "B_ij ≃ U x D(0,eps)".
 The intersection of two balls is not a union of normal eps-discs. For W = {y=0} and |w_i-w_j| = 2.9 eps, B_i∩B_j lies in {|y| < 0.385 eps}, inside N_{eps/2}: the right-hand side is 0, the left-hand side is not (take G = y). This happens whenever 2√2 eps <= |w_i-w_j| < 3 eps, which the chosen cover permits. On curved W the lens may miss W altogether, and then U is empty.
 Repair: cover by tubes. Let pr be the nearest-point projection, w_i an eps/4-net of W, U_i = {z in N_eps : |pr(z)-w_i| < eps/2}, contained in B(w_i,3eps/2) where F_i is defined (A15), and B_0 = C^n \ closure(N_{eps/2}). For i,j >= 1, U_i∩U_j *is* a union of whole normal eps-discs, and the one-variable inequality applies on each. Partition functions: (function of pr) times (cutoff in the distance), with bounded gradients. Pairs with i = 0 live outside N_{eps/2}, where s_r >= -C.
 In the last line, (B_i∪B_j)∩W should be (B(w_i,2eps)∪B(w_j,2eps))∩W.

**A18. p. 95, l. 22-26 (case p > 2). ERROR (repairable): "Since h is identically zero on a neighborhood of W".**
 h = -Σ_j F_j dbar phi_j. Near a point of W covered by two balls, h = -(F_1-F_2) dbar phi_1, and F_1 = F_2 only on W. So h vanishes on W, not near it (for n=1 it does vanish near W, the B_i being disjoint). The deductions "h e^{-phi} in L^infinity, and by the support of h, h e^{-xi} in L^p" fall; the last L^p was presumably meant to be L^infinity.
 Repair, shorter: only h e^{-xi-eps_j|z|^2} in L^2 is needed, and for p >= 2 this is Hölder: ||h e^{-xi} e^{-eps_j|z|^2}||_2 <= ||h e^{-xi}||_p ||e^{-eps_j|z|^2}||_{2p/(p-2)}. No support property is used.

**A19. p. 95, "a Theorem of Berndtsson states". Clarification.** The weight xi on the right is singular, phi on the left is not; the references should be checked for this form. It holds: the twisted L^2 estimate for the minimal solution (only i ddbar xi >= c omega is used) gives ||u e^{-xi}||_{L^2(Q)} <= C Σ_Q' e^{-delta d(Q,Q')} ||h e^{-xi}||_{L^2(Q')} over unit cubes; then s_r <= 0 and local regularity of dbar with the bounded-curvature weight phi pass to L^p. Also "u_j -> u" needs a subsequence.

**A20. p. 95-96 (case p < 2), "Since h is supported away from the singularity of xi". ERROR, same cause as A18.** The conclusion h e^{-xi} in L^infinity is still true: |h|e^{-xi} <~ Σ|G_ij/T| e^{-psi_r} with G_ij/T holomorphic, plus the sub-mean value property on slightly larger sets.

**A21. p. 81 Remark and p. 96: the range 1 <= p < 2. Possible completion (sketch, not in the paper).** The general L^p theorem is not needed, because h is special. As in A17 with exponent 2, and by the sub-mean value property on W, ||h e^{-xi}||_{L^2(Q)} <= C (∫_{W∩Q*}|f|^p e^{-p phi} omega^{n-1})^{1/p} =: C a_Q for every p >= 1. With A19, ||u e^{-phi}||_{L^p(Q)} <= C Σ_Q' e^{-delta d(Q,Q')} a_Q', and summing p-th powers gives ||u e^{-phi}||_p <= C||f e^{-phi}||_{L^p(W)}. This would make Theorem 1 unconditional on [1,2). It should be written out in full before being claimed.

**A22. p. 96, Remark: "is one step" -> "in one step". Typo.**

### Section 6

**A23. p. 96, first lines. Typo.** "As in section 1" -> "As in Section 5" (the TeX has `section~\ref{interp-thm}`, the label of Theorem 1, for `interp-section`). In the definition of D, phi_r is already used.
 p. 96-97, Proposition 6.1: (i) the H with |Re H - phi(x,0) + phi(x,t)| <= C is *minus* the function of Lemma 5.2; the signs used are the right ones. (ii) "Integration over W" needs the normal Jacobian bounded below, uniform for eps <= eps_o/2, not up to eps_o; integrate over N_{eps/2} otherwise. (iii) "e^{-p phi} ^ omega^n": delete the wedge. The constant 1/(2 pi) is correct. Clarification.

**A24. p. 98-99, Definition of K*, Lemmas 6.4, 6.5: tau_n(W) paired with phi∘tau_n. ERROR.**
 phi∘tau_n is the weight belonging to tau_n^{-1}(W). With the printed pairing Lemma 6.5 is false. n=1: let d dbar phi = 1 for Re z < -1 and 4 for Re z > 1, W of density 1.5 times the local critical density, tau_n(z) = z+n. Then D^-(W) = 1.5, but tau_n(W) = W+n converges to the sparse left half and phi∘tau_n to the dense right half, so D^-_psi(V) = 1.5/4.
 Correction: W_n = tau_n^{-1}(W) (or phi∘tau_n^{-1}), in all three places.

**A25. p. 98-99, proof of Lemma 6.5. Gap (quantifiers).** "For any z and eps there exists r > 0" is too weak to bound D^-_psi(V), a lim inf in r. The hypothesis gives more: there is r_0(eps) such that the inequality holds for **all** r >= r_0 and all z, with v depending on z and r. With r >= r_0 fixed, the limit argument gives D(V,z,r) >= (1-eps)alpha for all z. In the "Hurwitz" step, convergence of the masses on B(z,r) uses that V∩∂B(z,r) has zero area.

**A26. p. 98-99, displays of Lemma 6.5. Constant.** Theta_W -> pi Theta_W (three displays; A1).

**A27. p. 98, small points.**
 - Lemma 6.3: V may be empty (a hyperplane translated to infinity); allow this. The proof should say why the limit current has multiplicity one: the disjoint tubes prevent two sheets from merging. Clarification.
 - Lemma 6.4: "controlled by the constants in the estimate i ddbar phi = omega" -> "≃ omega"; "mutatis mutandi" -> "mutandis"; "i ddbar psi_n is uniformly Lipschitz" -> "psi_n is locally uniformly Lipschitz"; C_R^n must be independent of the index n as well, and n is also the dimension. Typo.

**A28. p. 99-100, proof of Lemma 6.7. ERROR in the proof; the lemma is true.**
 Printed: "By hypothesis there is a direction v such that the density of V in the direction of v is greater than 1. We will work on the line l = Cv ... Gamma = V∩l is a uniformly separated sequence with density > 1".
 The hypothesis gives, for each z and r, a direction v(z,r) for which the average over *all parallel lines* in the ball is large. It gives neither a direction independent of r, nor information on the single line through 0. Also V∩l need not be uniformly separated (tangencies).
 Counterexample to (6) for every line through 0. n=2, V = Lambda x C with Lambda a lattice of density 3/pi, 0 not in V; psi(z) = |x|^2 + M|y - s x|^2, s = 1/2 + (1/2) sin(eta log|z|), M = 30, eta small. psi is homogeneous of degree 2 up to the slow factor and i ddbar psi ≃ omega. The best direction at scale r is about (1, s(log r)), and D^-(V) >= 1.5 - O(eta) > 1 (numerically > 1.04 for eta = 0.02). But on l = C(1,s') the ratio at radius R is about 1.5/(1+M|s'-s(log R)|^2), with lim inf <= 0.18 for every s'; on C(0,1), Gamma is empty.
 
 Correct proof (no Jensen formula, no lines). Let F in BF^infty_psi, F|V = 0, F not 0, normalised so that u := log|F| - psi <= 0. Fix r with D(V,z,r) >= 1+delta for all z, and let u_r be the average of u over balls of radius r. Then u_r <= 0 is finite. F/T is entire, so i ddbar u_r >= Upsilon_V(.,r) - i ddbar psi_r, and at each z there is a unit v with (i ddbar u_r)(v,v) >= delta (i ddbar psi_r)(v,v) >= c > 0. These forms have continuous coefficients (V∩∂B has zero area). For 0 < eta < c the function u_r - eta|z|^2 tends to -infinity, so it has a maximum at some z_0. For the v of z_0, by continuity (i ddbar(u_r - eta|z|^2))(v,v) > 0 near z_0, so it is strictly subharmonic on the line z_0 + Cv near z_0, contradicting the maximum. QED

**A29. p. 99-100, (6) and the last displays. Constant (moot after A28).** Green's formula with the factor 4 means Delta = d^2/dz dz̄. Then the critical value of n(0,R)/∫Delta phi is **2/pi**, not 1 (phi=|z|^2: density 2/pi). So (6) should read "> 2/pi", and the last quotient "<= 2/pi + K/R^2": the previous display gives 2/pi, not 1. "Green's Theorem" also omits the term 2 pi phi(0), harmless.

**A30. p. 99, Lemma 6.7. Typo.** F in BF_phi^infty and phi = phi|l should have psi. "WLOG 0 not in V" should be: translate so that F(0) != 0.

**A31. p. 101, l. 4: "Since Sigma is sampling, R is onto and has closed range". Error of wording.** R is **injective** with closed range. It is not onto in general (a sampling sequence plus one point). What follows uses only injectivity. The representation (7) also uses Hahn-Banach and (c_0)* = l^1.

**A32. p. 102. Clarification.** "Lemma 3.2" -> "Proposition 3.2". The last "<=" in the display after (8) needs the D_sigma disjoint (eps less than half the separation) or "<~".

**A33. p. 102, end of proof of Theorem 2: "let eps > 0 be such that D^-(W) > 1+eps". Constant (false as stated).** One needs D^-_{phi+eps|z|^2}(W) > 1. If i ddbar phi >= C omega, the new density is >= D^-_phi/(1+eps/C), so the condition is D^- > 1+eps/C. For phi = |z|^2/10, D^- = 1.2, eps = 0.1 the printed condition holds and the new density is 0.6. Correction: "eps so small that D^- > 1+eps/C".

### Section 7

**A34. p. 104, twice: |a_jk|^p e^{p phi(gamma_j,lambda_jk)} -> e^{-p phi}. Typo (sign).** p. 105: "= {a_jk}" -> "= a_jk". "for some absolute constant" -> independent of j.

**A35. p. 104, formula for D(W,x,r). Constant and gap.**
 - Constant: numerator lacks the factor from i ddbar log|T| = pi[W]. With Lebesgue Area and Vol, and Delta = d dbar as on p. 100, it is pi/2.
 - phi(x) should be phi_r(x). For Theorem 3 this is harmless: S(H) = det H/H_22 is concave in H, so S(phi_r) >= average of S(phi).
 - From area to counting: for density rho, ΣArea/Vol -> rho while #/r^2 -> pi rho. So with Delta = d dbar the ratio of the two sides of (9) tends to **2D**, not D. (9) gives D < 1/2, sufficient but not sharp.
 - (9) is strict but not uniform, and r is not quantified. D^+ < 1 needs LHS <= (1-delta) RHS for some r and all z, w.

**A36. p. 105, Theorem 4, condition (10). ERROR: the statement is false.**
 By A35, (10) only gives D > 1/2. Counterexample: phi = |z|^2+|w|^2, Gamma a lattice of density 1.5/pi, all Lambda_j = Lambda a lattice of density 3/pi (1.5 times critical). As r -> infinity #(Gamma∩D(z,r))/r^2 -> 1.5 uniformly in z, and the right side of (10) times Delta_z phi is 1, so (10) holds for some r. But the Weierstrass sigma function of Gamma satisfies |sigma(z)| <= C e^{0.75|z|^2} after the usual normalisation, so F(z,w) = sigma(z) is a nonzero element of BF^p_phi vanishing on Sigma. With the standard Laplacian (10) is weaker still and the same example works.
 Correction, with Delta = d dbar: put the factor 1/2 on the left of (9) and (10), and a uniform gap.

**A37. p. 104-105, Theorems 3 and 4 (take phi = |z|^2+|w|^2 below): missing uniformity in j. ERROR: both statements are false even with the right constant.** "An interpolation operator can be constructed with norm depending only on the density of the sequence" is false.
 - Separation (Thm 3): Lambda_j = {0, 1/j}, Gamma sparse. Each density is 0, (9) holds, but Sigma is not uniformly separated, hence not interpolating.
 - Scale (Thm 3): Gamma sparse, Lambda_j = L∩D(0,j) with L a lattice of twice the critical density. Uniformly separated, each Lambda_j finite so of density 0. If Sigma were interpolating, the constants would be uniform (closed graph), hence uniform for the Lambda_j, and in the limit L would be interpolating.
 - Scale (Thm 4): Lambda_j = L \ D(0,j), Gamma a dense lattice. Each Lambda_j has lower density 2, but Sigma has arbitrarily large holes around the points (gamma_j,0), so normalised reproducing kernels there violate the sampling inequality.
 Correction: assume Gamma uniformly separated (needed for W uniformly flat), the Lambda_j uniformly separated with one constant, and the density bounds valid for all r >= r_0 with r_0 independent of j.

**A38. p. 105, proof of Theorem 4: "Condition (10) implies that W is sampling". Gap beyond the constant.** D uses phi_r and (10) uses phi. Here the concavity of S goes the wrong way: S(phi_r) >= average of S(phi), so (10) does not bound S(phi_r) from above. Repair: in A28 do not average phi. For F vanishing on W, w = log|F| - log|sigma| + (log|sigma|)_r - phi (average in z only) satisfies i ddbar w(v,v) > 0 in the direction v(z,w) minimising i ddbar phi(v,v) with v_1 = 1, using exactly the pointwise S(phi). This still needs a uniform gap and the passage to limits. Sketch only.

**A39. p. 105, paragraph after Theorem 3: "the reader can check that condition (9) does not hold". ERROR.**
 With phi = |z|^2+|z+w|^2: phi_zz̄ = 2, phi_zw̄ = phi_ww̄ = 1, det = 1, right side 1/2. In the notation of the theorem the first sequence is {0}, so the left side is at most 1/(2r^2) < 1/2 for every r > 1. Condition (9) holds. This agrees with the paper's own remark that W has density 0. So the example does not show that (9) is not necessary.
 Minimal correction (suggested by STATE.md, confirmed here): exchange z and w in (9), i.e. regard Sigma as lying on the lines {w = gamma}, each carrying the single point 0. The condition then reads #(Gamma∩D(w,r))/(r^2 Delta_w phi) < 1/2, with Delta_w phi = 1, and it fails because Gamma has normalised density in (1/2,1) for phi(0,w) = |w|^2. This is surely what was meant. (Equivalently: Sigma = Gamma x {0} and phi = |w|^2+|z+w|^2.)
 Another example, with no exchange: phi = |z|^2+|w|^2, Gamma a lattice of density above critical, each Lambda_j a single point lambda_j, with |lambda_j - lambda_k| >= R for j != k and R large. Then Sigma has separation >= R and is interpolating, while (9) fails.
 The phrase "unlike the case of lattices mentioned above" refers to products Gamma_1 x Gamma_2.

### References

**A40. p. 106. Typo.** [Ber-01] "t Weighted" -> "Weighted", "Plub." -> "Publ."; [B-64] "certian" -> "certain"; [Dem-82] "holomorhpe" -> "holomorphe"; [BO-95] "Ortega Cerdà" -> "Ortega-Cerdà"; [MMO-03] "Ortega-Cerdá" -> "Ortega-Cerdà". Listed but never cited: [Hor-90], [Seip-92], [Seip-93], [SW-92]; Hörmander's theorem (p. 95) is used with no citation. [SV-03] is a 2005 preprint.

## 3. Candidates in STATE.md (read only after sections 1 and 2 were written)

| Candidate in STATE.md | Verdict | Here |
|---|---|---|
| Lemma 6.7 proof wrong (v depends on r, z; average over parallel lines) | confirmed, with a counterexample to (6) for every line through 0; same kind of repair (maximum principle) found independently | A28 |
| p. 95, "h is identically zero on a neighbourhood of W" false | confirmed; it affects p > 2 and p < 2, not p = 2. The L^2 membership for p >= 2 needs only Hölder | A18, A20 |
| Berndtsson's theorem applied to the singular xi, constants need two-sided bounds | confirmed as a gap in the citation. The paper only claims dependence on the bounds of phi, and the inequality seems true in the form used, by the twisted estimate; dividing by T is a valid alternative | A19 |
| Theorem 1 true for 1 <= p < 2 | plausible, agrees with my sketch; not proved in full by me | A21 |
| Upsilon_W equals the average of Theta_W up to pi | confirmed; the same pi is missing in Prop. 4.1, Lemma 6.5 and the formula for D on p. 104 | A1, A12, A26, A35 |
| (9)/(10) normalisation (factor 2) | confirmed for Delta = d dbar: compare #/(2r^2) with det/phi_ww̄. (9) is then only non-sharp; (10) makes Theorem 4 false | A35, A36 |
| (9)/(10) need a uniform gap; Gamma uniformly separated; Lambda_j uniform in j | confirmed, with counterexamples for the uniformity in j | A35, A37 |
| p. 105 example: (9) holds as written, exchange z and w | confirmed, both parts. I had found the first part only | A39 |
| Prop. 3.2(A), proof sketchy | confirmed; moreover the step "must meet {0} x D" is wrong for n >= 3. The statement is true | A7 |
| "R is onto" in Lemma 6.9 should be injective | confirmed | A31 |

No candidate is refuted. Not in STATE.md: A10 (polynomial graphs), A17 (slicing of B_i∩B_j), A24 (tau_n against tau_n^{-1}), A33 (choice of eps), A38 (phi against phi_r in Theorem 4), A14, A15, A25, and the constants A9, A13, A29.

## 4. Summary

| Class | Items |
|---|---|
| Error in a statement | A10, A24 (Lemma 6.5 with the printed K*), A36, A37, A39 |
| Error in a proof, repairable | A17, A18, A20, A28, A31 |
| Gap | A6, A7, A9 (volume display), A14, A15, A25, A35 (phi_r, uniform gap), A38; A21 is acknowledged in the paper |
| Constant | A1, A9, A12, A13, A26, A29, A33, A35 |
| Typo, clarification, simplification | A2, A3, A4, A5, A8, A11, A16, A19, A22, A23, A27, A30, A32, A34, A40 |
