# A second argument via opposite unipotents

Working proof, 20 December 2026. This alternative removes the Hecke recurrence from the imaginary quadratic argument. It also suggests a broader converse statement independent of the recent external Artin holomorphy reports. Keep all global hypotheses explicit.

## Main observation

Use the notation and finite-order hypotheses of ANGULAR.md. Write l(c) = [[1,0],[c,1]]. Take any smooth finite vector V and any u ∈ A_f. For each k,l ≥ 0 the claim is

    ∂ₓᵏ ∂x̄ˡ (F_{R(l(u))V} − F_V)(0,r) = O_N(r^N)   (r↓0)             (L)

for every N, where R(g)V(h) = V(hg). This works without a Hecke eigenvalue or a ray class prime.

In fact, for every c ∈ K× one has

    F_{R(l(−c))V}(−1/c,r) = ω∞(−conj(c) r) F'_{V}(1/c,1/(|c|²r)).   (R)

Here the vector at infinity is invariant on the right by a(S¹), and F' uses its right translate by w. For the spherical Artin case F'=F and the factor is one. Apply the vertical identity at the input with finite component l(−c) and left rational matrix l(c). The finite component becomes 1. Use the archimedean identity

    l(c) n(−1/c) a(r) = (−c r) I₂ n(1/c) a(1/(c²r)) w.

Writing the diagonal parameter as its modulus times θ=|c|²/c² and using a(θ)w=w diag(1,θ) produces the stated central factor. The required equality under left l(c) holds on this line by l(c) = [[−1/c,−1],[0,−c]] w n(1/c), the diagonal functional equation for the appropriate finite translate, and rational upper triangular invariance. It does not assume global automorphy.

The right side of (R) is independent of the finite congruence class of c. Choose a nonzero fractional ideal I so l(Î) fixes V. By additive approximation there is c₀≠0 in K with c₀+u ∈ Î. Take a positive integer Q with Qc₀ ∈ I. For θ ∈ O nonreal set cᵢ=c₀(1+Qiθ). For c=n cᵢ the left finite vector in (R) is V when n∈Qℤ and R(l(u))V when n∈1+Qℤ. These statements use only the finite components of c. Apply the one-ray proof of ANGULAR.md to the two differences of (R), with n comparable to r⁻² and vᵢ=−1/cᵢ. Both have k-th real derivatives in n of size O_k(r^(k−B)) for one fixed B. The resulting difference at x=r²h vᵢ is flat for every fixed h>0. Extracting the Taylor coefficients by the two fixed Vandermonde inversions proves (L). This is precisely the two-progression comparison in RayTransfer.lean with q=Q, without invoking its later Hecke specialization.

## Local consequence

For χ unitary, shift away its norm power. Use k,l with kl=0 and χ∞(z)=(z/|z|)^(l−k). Unfold the integral of the differentiated archimedean Whittaker vector as in ANGULAR.md. In each finite idele class tⱼ, the new finite vector is R(a(tⱼ))R(l(u))V=R(l(u/tⱼ))R(a(tⱼ))V. Thus (L) implies that the global zeta integral with finite vector (R(l(u))−1)V is entire and bounded on each finite vertical strip. No angular functional equation has yet been used.

Fix a finite place v, take u supported there and choose the other finite vectors to realize their local twisted factors up to nonvanishing exponentials. Under the dual Whittaker map W↦W̃ the difference at v becomes (R(n(−uᵥ))−1)W̃. Its local zeta integral for χᵥ⁻¹ at 1−s can be made a nonzero constant. Indeed choose uᵥ with ψᵥ(−uᵥ)≠1. On a small open subgroup of units around 1 the multiplier ψᵥ(−uᵥ t)−1 is a nonzero constant. Take W̃(a(t)) there equal to χᵥ(t), zero elsewhere, using the compactly supported part of the Kirillov model. The local functional equation [Agarwal–Krishnamurthy (2.5)](https://arxiv.org/pdf/2611.02217) then gives at v a nonvanishing exponential times

    Lᵥ(s,Πᵥ⊗χᵥ) / Lᵥ(1−s,Πᵥ^∨⊗χᵥ⁻¹).

Consequently for **every** finite v the following product extends holomorphically, with bounds on finite vertical strips,

    P∞(s,χ) Λ(s,Π⊗χ) / Lᵥ(1−s,Πᵥ^∨⊗χᵥ⁻¹).                           (Z)

P∞ is a nonzero constant for Artin parameters. The zeta integral realizes the meromorphic expression on an initial right half-plane. Since Lᵥ(1−s) is reciprocal polynomial, even a meromorphic continuation of the angular twist follows by division. With a tempered finite parameter the only possible poles from the local factor in (Z) are on Re s=1. Hence the dual functional equation removes them in the Artin case, independently of (5)–(7).

## General version to audit

Take a generic restricted tensor product over an imaginary quadratic field, with automorphic central character and a generic unitary archimedean principal series induced by χⱼ(z)=(z/|z|)^aⱼ |z|_ℂ^tⱼ with |Re tⱼ|<1/2. Assume absolute convergence in a right half-plane, the usual local theory and polynomial coefficient bounds for all finite translates, and the global functional equations. For finite-order twists assume entire completions of finite order. Choose the a(S¹)-fixed Whittaker test of [Popa, complex case](https://www.imar.ro/~apopa/whitform.pdf) realizing the untwisted archimedean L factor. Its spherical condition along the diagonal suffices for (R). Its w-translate on the diagonal is ω∞ times the corresponding dual radial test, by the local functional equation and Mellin inversion. Both have Bessel growth, with phases differentiating on each positive real ray. The archimedean ratio in (Z), up to a constant, is

    P∞(s,χ) = ∏ⱼ Γℂ(s+tⱼ+(|aⱼ|+|l−k|)/2) / Γℂ(s+tⱼ+|aⱼ+l−k|/2).

This is polynomial, with zeros strictly left of Re s=1/2. Choose an auxiliary finite-order twist η highly ramified at one good place v. For every χ unramified at v the local factors of (Π⊗η)⊗χ and its dual there are one. Apply (Z) to ηχ and the dual version to (ηχ)⁻¹. The meromorphic functional equation removes the possible archimedean zeros by reflection. Strip bounds follow by dividing by the fixed polynomials away from their finitely many zeros. The resulting family is the one required by [Agarwal–Krishnamurthy, Lemma 4.8](https://arxiv.org/pdf/2611.02217) with Σ={v} and scalar 1. Untwisting gives an isobaric weak match. This conclusion allows two distinct infinite-type Hecke characters in an isobaric sum, whose finite-order twists can all be entire. A general cuspidality assertion from the finite-order entireness alone would fail in that example.

## Check boundary

The consolidated draft is [claims/angular.pdf](claims/angular.pdf), with [source](claims/angular.tex). Run `./check_angular.sh` for both proof paths. Lower.lean verifies the two additive cosets and progression construction. LowerMellin.lean passes from interpolation through Mellin integrals to a pole removal criterion including the local polynomial. Weyl.lean checks the rational matrix identities and the nonzero unit integral on the prescribed local test. The all-places input, construction of the test in a Kirillov model and global unfolding are paper arguments. The combined 58 roots replayed with 49,877 dependencies. DIHEDRAL.md gives a separate numerical test, including the lower translates.
