# A rank-three comparison at the finite places

Working calculation. It records the term that obstructs a direct extension of the rank-two interpolation. It proves a local identity, with no global automorphy assertion.

Use ordinary permutation matrices. Let w have rows e₂,e₃,e₁. Write nᵢⱼ(x)=1+xEᵢⱼ and s for the transposition of the last two coordinates. Let W be a Whittaker function for ψ on the upper unipotent with character ψ(n₁₂+n₂₃). For c,t nonzero, put A=t/c and z=cx. Direct multiplication gives

    w diag(t,1,1) n₁₃(x) n₁₂(1/c) n₂₁(−c)
      = n₁₂(−z) n₁₃(c/t) diag(−c,1,A) s n₂₃(z).

Thus a Whittaker integral in x produces ψ(−z), along with the Jacobian |c|⁻¹. This is the extra factor appearing if we try to repeat the lower-unipotent argument on the transformed GL₃ × GL₁ integral.

## Local formula

Work over any nonarchimedean local field with uniformizer π, valuation ν, residue cardinality q and additive character ψ of conductor O. The measure satisfies vol(O)=1. Suppose W is right GL₃(O)-invariant. For ν(C)=m≥0 write

    I(C,A) = ∫ W(diag(C,1,A) s n₂₃(z)) ψ(−z) dz,
    W₀ = W(diag(C,1,A)),
    Wᵣ = W(diag(C,πʳ,Aπ⁻ʳ))     (1 ≤ r ≤ m),
    d = ν(A),   a = Aπ⁻ᵈ.

The unit ball contributes W₀, which vanishes unless d≤0. For each r=1,...,m the shell ν(z)=−r contributes Wᵣ times

* zero if d>2r, through the vanishing of Wᵣ,
* −1 if r=1 and d<2,
* zero if r>1 and d<2r,
* the sum over u in (O/πʳ)× of ψ(π⁻ʳ(−u+a⁻¹u⁻¹)) if d=2r.

There are no further shells. For d=2m with m>0 the last contribution is the entire integral. Its Whittaker factor is ω(π)ᵐ W(1), for ω the central character. Thus the outermost coefficient remains even if the two noncentral Hecke parameters are varied.

### Proof

For z outside O, matrix multiplication gives

    diag(C,1,A) s n₂₃(z)
        = n₂₃(1/(Az)) diag(C,−1/z,Az) n₃₂(1/z).

Right invariance absorbs the last factor and the unit parts of the diagonal. Right invariance under integral upper shears and left Whittaker equivariance imply that a nonzero diagonal value requires nonincreasing valuations. Thus r≤m and d≤2r. In that range the remaining shell integral is exactly the finite sum

    ∑_{u ∈ (O/πʳ)×} ψ(π⁻ʳ(−u+π^(2r−d) a⁻¹u⁻¹)).

Indeed z=π⁻ʳu and each class of z modulo O has measure one. When d<2r and r>1 group the lifts of each unit modulo π^(r−1). In the inverse term their differences are integral after all factors. In the linear term the differences run through a nontrivial additive character on the residue field, summing to zero. For r=1 and d<2 the sum over the nonzero residue classes is −1. At equality d=2r the term is the displayed Kloosterman sum. Finally, for r=m=d/2 the diagonal is central modulo units. This proves the formula, including in residue characteristic two.

### Scope and checks

Run python3 -I check_rank3.py. The matrix check is over exact rational examples. The shell check for rational primes uses exact comparisons of integral combinations of roots of unity modulo the prime-power cyclotomic polynomial. A separate lifting procedure counts solutions to xy=1/a by the value of y−x. rank3-report.txt records the tests, including the change from reversing the sign. The general proof above does not require a nonzero Kloosterman value at every parameter.

The coefficient at d=2m has conductor πᵐ in its unit variable. Consequently one cannot treat the transformed finite part as fixed along an arbitrary arithmetic progression of c. A viable strategy must account for that high-conductor term, for instance by summing over the numerator, or prove a different functional identity.
