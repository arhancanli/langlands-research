# Rational backgrounds in the unit orbit

Continuation of [UNITS.md](UNITS.md). This addresses a divisibility condition on test numerators. It does not yet give a converse theorem.

Let λ>1, r=λ⁻¹, n≥1. Suppose we have two phases uⱼ=exp(ixλʲ), vⱼ=exp(iyλ⁻ʲ) and bounded complex coefficients βⱼ such that

    βⱼ vⱼ = β_{j+n} uⱼ.

No periodicity is needed for the algebraic estimate. The phase of one residue with its coefficient is

    Pₐ = βₐ ∏_{k<0} u_{a+kn} ∏_{k≥0} v_{a+kn}.

It is unchanged if a is replaced by a+n. For any integer m it is convenient to sum over m≤a<m+n. There is an exact expansion

    ∑ₐ Pₐ = ∑_{m≤a<m+n} βₐ
        + ∑_{j<m} β_{j+n}(uⱼ−1) + ∑_{j≥m} βⱼ(vⱼ−1)
        + ∑_{h≥1}∑ⱼ β_{j+n}(uⱼ−1)(v_{j+hn}−1) ∏_{k=1}^{h−1} v_{j+kn}.

To see this, work on one progression, indexed temporarily by consecutive integers. Start with βₚ∏_{i=p}^q vᵢ. Telescope in the largest index, getting βₚ plus the sum of (vⱼ−1)βₚ∏_{p≤i<j}vᵢ. The second factor in each term is

    βⱼ + ∑_{p≤i<j} β_{i+1} (uᵢ−1) ∏_{i<k<j} vₖ.

This is a telescoping sum by compatibility. Split the resulting term βₚ+∑βⱼ(vⱼ−1) at the chosen cut. Convert each negative-side summand to β_{j+1}(uⱼ−1) plus β_{j+1}−βⱼ. The constant part telescopes to β at the cut. Send the two endpoints to infinity. The head and tail sums converge absolutely by geometric decay. For the pair sums, write X=|x|, Y=|y|. For D=hn the absolute majorant divided by sup|β| is bounded by

    ∑ⱼ min(2,Xλʲ) min(2,Yλ^(−j−D)).

Between −D and 0 each term costs at most XYrᴰ. Below −D sum 2Xλʲ and above 0 sum 2Yλ^(−j−D), so the total is at most rᴰ ((D+1)XY + 2(X+Y)r/(1−r)). Choose the cut and representative to balance X and Y up to a factor λ. If XY has a fixed positive lower bound, this is O((D+1)XYrᴰ). Summing h≥2 gives the same order of error as in the integral case. This proof also covers coefficients that vanish.

## Arithmetic realization

In a real quadratic field take ε=(λ,λ⁻¹) and q=εⁿ−1. Suppose b,d are integral with d≠0 and a=(1+bq)/d integral. For a coefficient α in the trace-dual of the ring of integers put

    βⱼ = exp(2πi Tr(α b εʲ/d)),    x=2π(α/d)₁,    y=−2π(α/d)₂.

Then β_{j+n}/βⱼ equals exp(−2πi Tr(α εʲ/d)), since bq/d=a−1/d, giving precisely βⱼ vⱼ=β_{j+n}uⱼ. The resulting Pⱼ is exp(2πi Tr(α a εʲ/q)). The dual fraction a/q=b/d+1/(dq) appears when the original numerator d is invertible modulo q. In contrast to the first method, d need not divide q. If n stays in a fixed progression modulo the order of ε at d, the choice of b can be fixed. When that order also divides changes in n/2, the β weight in the centered adjacent term stays fixed too. A separate vector argument is necessary at primes of the conductor.

The consequence is a paired identity with one test at horizontal scale d and the other at reciprocal scale 1/d with rational background b/d. The missing step is again to separate the average into individual unit characters. Neither the generalization nor a larger set of d alone implies that separation.

The finite identities for transport, expansion, change of cut and the error after keeping the adjacent pair are in Background.lean. The numerical control is python3 -I -B check_background.py with mpmath. The proof of convergence and arithmetic application in this note are on paper.
