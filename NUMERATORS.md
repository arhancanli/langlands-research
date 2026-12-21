# Angular sampling at fixed norm

Continuation of [the real quadratic reduction](claims/period.pdf). This note proves two facts about averaging over numerators. One can arrange arbitrarily many well-conditioned measurements on a trigonometric polynomial. For the individual side in the domain of absolute convergence there is a simultaneous loss of size at every fixed compact range of v. The loss is faster than every power of the number of angles. This explains why keeping the radial variable fixed is a poor way of trying to invert the joint identity.

## Common period

Use a totally positive unit ε=(λ,λ⁻¹) fixing V, with L=log λ and Ω=2π/L. Keep ε fixed. Use the longer period εᴺ in the manuscript, for N a positive integer. At this period the coefficient of angular indices k,l in (6) is zero unless N divides k−l. Indeed each old orbit splits into N orbits and summing its phases gives the sum of N powers of exp(−2πi(k−l)/N). For totally positive d with absolute norm D put θ(d)=log(d₁/√D) modulo L. In the surviving terms the d-dependent factor is

    D^(−i(k+l)Ω/(2N)) exp(−ihΩθ(d)),    h=(k−l)/N.

Thus different d with equal D separate the relative index h without changing the radial factor. This argument uses factors of the longer unit εᴺ, and does not change the base logarithmic period in the angular variable.

## Existence with a uniform inverse bound

Given K≥1, put m=2K+1 and choose tolerance δ=1/(4m(K+1)Ω). For j=0,...,m−1 let θⱼ=jL/m. Choose totally positive algebraic integers uⱼ with

    |log((uⱼ)₁/(uⱼ)₂) − θⱼ| < δ.

This follows by rounding (T exp θⱼ,T) in a fixed integral lattice. Both errors in the embeddings stay bounded independently of T, so T of order 1+1/δ suffices with constants depending only on the field and ε. Let Q be the product of the positive norms of the uⱼ. Set

    dⱼ = M Q uⱼ / conjugate(uⱼ).

These are in M O since the ratio is uⱼ²/N(uⱼ). All are totally positive of norm D=M² Q². Choose N to make εᴺ equal to 1 modulo M² Q² O. This implies the simultaneous conditions of §2, because M dⱼ divides M² Q². Such N exists by finiteness of the group of units of the quotient. One can take N≤M⁴ Q⁴ and log Q=O(m log(2m)) for this construction.

For any trigonometric polynomial f(θ)=∑_{|h|≤K} cₕ exp(−ihΩθ), Fourier inversion at the exact grid bounds the coefficient maximum by the value maximum there. At each of the chosen points the change is at most m K Ω δ times the coefficient maximum. Consequently

    max |cₕ| ≤ (4/3) maxⱼ |f(θ(dⱼ))|.

In fact the perturbed value matrix is square and invertible, and the bound holds for the operator norm of its inverse from the sup norm to the sup norm. The estimated norm is independent of N. For an infinite series an additional tail estimate is necessary.

## Many available angles at a prescribed period

A second construction works without choosing N after the numerators. It controls cardinality only. Write Δ for the positive discriminant of the field. Choose ε at the outset congruent to one modulo M² and modulo the product of fixed integral ideal representatives for all narrow ideal classes, taking the product of these moduli. For each sufficiently large divisor a of N divisible by Δ, take a primitive prime ideal dividing εᵃ−1. Its existence is [Schinzel's theorem, stated as Theorem 1.2 in Flatters](https://arxiv.org/pdf/0708.2190#page=1). The rational prime p below this ideal is split. To see this, discard finitely many primes once and for all by requiring a to be large, since the order at any fixed prime is bounded. At an inert prime, conjugation of ε is inversion and also the p-power map, so a divides p+1. But p≡−1 modulo Δ forces splitting since the quadratic character of the real quadratic field is even. At a split prime the two orders agree because conjugation is inversion. Thus distinct a give distinct rational primes, and both prime ideals over each p divide εᴺ−1.

If there are t such divisors, form 2^t integral ideals by taking one of the two prime ideals above each of the t primes, always once. Their norms are equal. At least 2^t/h⁺ of them are in the same narrow class, h⁺ the narrow class number. Multiply each of these ideals by the fixed representative for the inverse class and by (M). Choose a totally positive generator d. The primes used were disjoint from the fixed factors, so M d divides εᴺ−1. Their ideals differ, hence their angles modulo L are distinct. Along N equal to Δ times the product of the first s primes, t≥2^s−O(1). The resulting count grows faster than any power of N by the elementary upper bound log N=O(s²), for instance from Bertrand's postulate. The stable inversion assertion in the preceding section is separate.

## A uniform obstruction at the balanced heights

Let H be the number of *distinct* angles modulo the base period L from admissible d of equal norm D at period N. Put

    Q_N = |Norm(εᴺ−1)| = λᴺ(1−λ^(−N))²,    R = Q_N/D.

Then, for every δ>0,

    H ≪δ min(D,R)^δ.                                           (A)

For an ideal of norm D the totally positive generators yield at most the fixed index of the chosen unit in the totally positive unit group. The number of ideals of norm D is at most the ordinary divisor count, by inspecting split, inert and ramified primes. This gives the first bound. The injective map of ideals (d) ↦ (εᴺ−1)/(d) gives the second since the quotient is integral of norm R. This argument includes the case of nontrivial narrow class group.

Consider the separate bilateral transform E of §4 for the longer unit, with the positive factor D^(w−1/2) inserted. For v in any fixed compact positive interval and w in a compact subset of Re w>1,

    |D^(w−1/2) E(w,v)| ≪_{A} H^(−A)     for every A>0.          (B)

Indeed the scale at index n is X=D λ^(−nN). Up to a bounded v-factor its contribution is

    X^w ∑_{[α] mod εᴺ} bα Cₙ(αd) Φ(vX |Norm α|).

The correlation here uses the longer unit. On expanding it, summing over all the N representatives of a base orbit amounts to summing over j in all of ℤ with base λ. Put u=|α₁d₁| λʲ, z=|α₂d₂| λ^(−j−nN), so uz=X |Norm α|. Then

    ∑ⱼ min(2,2πu) min(2,2πz) ≪λ 1 + |log(X |Norm α|)|.

For example split at u=1 and z=1 and bound both outer tails geometrically. This uniform estimate avoids any constants growing with N. On X≥1 the contribution is O_B(X^(−B)) for any B by rapid decay of Φ. On X≤1 it is O(X^c) for a fixed c>0 by the coefficient bound, dyadic counting and the bounds on Φ at zero. One may take any c less than the infimum of Re w−1 on the compact set. Summing geometrically over n≤0 gives O_B(D^(−B)). For n≥1 the first scale D λ^(−N)=(1−λ^(−N))²/R is at most 1/R, so this sum is O(R^(−c)). Now (A) gives (B).

The loss applies to the separate transforms on fixed compact v-intervals. It does not preclude an argument using moving v, a different normalization or the terms shifted by λᴺ in the joint expression. It rules out recovering a nonzero fixed value simply by projecting the separate samples at fixed v with polynomially bounded weights and taking the limit as H grows.
