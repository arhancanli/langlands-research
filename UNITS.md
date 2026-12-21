# Real quadratic investigation

Speculative working notes. The finite-order Mellin argument only gives an integral over the positive norm-one archimedean torus modulo a unit subgroup. The pointwise imaginary quadratic argument fails as written. The following is a different approach to this obstruction. No theorem asserted.

Let ε be a totally positive unit of norm one, equal to one at the level, with first embedding >1, and put ℓ = log ε₁. Fix d integral nonzero. Use positive n in a progression of multiples so that cₙ=(εⁿ−1)/d is integral at level M. The unipotent matrix [[1,0],[cₙ,1]] gives an averaged vertical identity at xₙ = 1/cₙ and −xₙ with heights y and 1/(|N cₙ| y). At level M one may average over the period nℓ of εⁿ if d belongs to M. The archimedean horizontal coordinates of the orbit are exactly

    (d₁ e^((j−n)ℓ), −d₂ e^(−jℓ)) / (1−e^(−nℓ)),     0≤j<n.

This is a special orbit. Near either endpoint one coordinate can be large. In the middle both are small. After reducing the heights by units, view the left side as a sum over j of integrals on a fixed interval in the log ratio. Ordinary uniform interpolation on the full period is unjustified. Instead decompose each horizontal value into its value at zero, two one-coordinate increments and the mixed difference

    F(x₁,x₂) − F(x₁,0) − F(0,x₂) + F(0,0).

Write δ ≍ e^(−nℓ/2) for the balanced scale and y=δv. The mixed difference costs
O(y^(−B) min(1, |x₁|/y) min(1, |x₂|/y)) by the derivative bounds after reducing heights. Its tails are summable in j. The two one-coordinate sums are nearly independent of n at fixed y, up to explicit Taylor corrections. Take mixed differences in the two heights y and y′ ≍ δ²/y, shifting n by whole periods. This is intended to kill terms depending on only one of the heights. Control all errors at the scale of an individual pole before using the idea.

Equivalently unfold the mixed sum over all integer translates. On a Fourier coefficient with generator α this gives the product kernel

    ∑_{j∈ℤ} (exp(2πi α₁ d₁ ε₁ʲ δ)−1) (exp(−2πi α₂ d₂ ε₁⁻ʲ δ)−1).

The Mellin transform in δ should recover all norm-one frequencies by the Fourier series of a periodization. For spherical real places, an archimedean frequency μ and a putative pole s give a term whose auxiliary Mellin kernel is, up to shifts, signs and exponential factors,

    Γℝ(z+iμ) Γℝ(z−iμ) Γℝ(s−z)^4 /
    (Γℝ(1−z−iμ) Γℝ(1−z+iμ)).

The location of its poles should be compared to reflection z↦2s−1−z. Need exact signs, parity, aliasing on the progression in n, and uniform estimates over all frequencies. A possible way to avoid assuming uniform pole separation is to form a double generating series in n and the Mellin variable of y. Start only where absolutely convergent. Use the functional equation on the finite twists for each n. Determine if the residue coefficients of the nontrivial unit frequencies can be isolated by varying d and then compared under reflection. Infinite meromorphic sums may have accumulating poles, so analytic continuation of a termwise series cannot be presumed.

Observation to pursue next. The periodization above involves the same ratio of gamma factors that occurs in the **archimedean functional equation**. On taking the Mellin transform in y first and introducing a second Mellin variable for the mixed kernel, the unknown nontrivial twists occur at shifted arguments. The global meromorphic functional equation for those twists may convert the reflected sum into the original integrand. In that case the only difference is contour residues. Try isolating a residue using compact tests in the two horizontal coordinates or traces over all d modulo a fixed ideal.

### Obstruction to a naive second Mellin transform

For t = exp(−nℓ), consider the additive-twist orbit sum Aₙ(s) and form ∑ t^(w−s) Aₙ(s). The natural absolute convergence boundary after subtracting endpoint Taylor terms is still Re w > 1. In the mixed transform expect terms of the form L_μ(w+iτₖ) K_μ(w−s+iτₖ) with τₖ from sampling in n. The μ lie in a lattice commensurable with the τₖ. Thus poles in the auxiliary variable s coming from K_μ overlap. Isolating a single frequency by an s-residue is unwarranted. A varying numerator, a spectral projection, or a different way to remove the unit period is needed. Do not shift through the union of infinitely many divisor sets.

The exact endpoint accounting can be studied with uⱼ = exp(2πiα₁d₁ε₁ʲt/(1−t)), vⱼ = exp(−2πiα₂d₂ε₁⁻ʲ/(1−t)). Because Tr(αd εʲ) is integral, Pⱼ = uⱼvⱼ is n-periodic. Summing (uⱼ−1)(vⱼ−1) over all integers subtracts the two single-coordinate contributions from the n-periodic sum on 0≤j<n, and adds the tails (Pⱼ−vⱼ)−(uⱼ−1) for j<0 and (Pⱼ−uⱼ)−(vⱼ−1) for j≥n. For large Re s the tails expand as series of further Fourier moments. At the critical scale a proof needs to track these errors after regularization.

### Exact periodization at the special denominators, 21 December Dubai

The identity behind the mixed difference has an exact version. Put λ=ε₁>1 and a=αd, with Tr(a εʲ) integral for all j in ℤ. Define

    bⱼ(a) = exp(2πi a₁ λʲ)−1 = exp(−2πi a₂ λ⁻ʲ)−1.

The two descriptions give geometric decay at the two ends of ℤ. At fixed n>0 and j=0,...,n−1 one has

    exp(2πi Tr(a εʲ/(εⁿ−1))) = ∏_{k∈ℤ} (1+b_{j+kn}(a)).

Use the first description for k<0, the second for k≥0 and sum two geometric series. Summing this product in j gives the exact orbit sum. Its constant and linear parts are n and ∑ⱼ bⱼ. Its quadratic part is ∑_{h≥1}∑ⱼ bⱼ b_{j+hn}. Higher order terms involve spans of at least 2n. This decomposition avoids approximating an oscillatory endpoint. The bilateral transform of Cₙ=∑ bⱼ b_{j+n} is B(z)B(−z) with B(z)=∑ bⱼ λ^{zj} for |Re z|<1. In −1<Re z<0 use the first coordinate for the Mellin periodization of B(z), and for 0<Re z<1 use the second. Their product sees the missing angular Hecke characters. The challenge is to exploit the finite-order functional equations to isolate those terms.

At the Euler level n-dependent coefficients and the variable y can be separated. In a scaled generating series ∑ λ^{−n(w−s)} Aₙ(s) the dual transformation s↦1−s preserves w up to the expansion of (1−λ⁻ⁿ) and an explicit conductor constant. The higher correlations give better convergence inside the strip when Re s is large. The quadratic term reaches its natural absolute boundary at Re w=1. Any attempt to extend through this boundary must justify the joint-domain step, especially the alias frequencies described above.

## Quantitative estimate with no combinatorial loss

For a finite ordered interval J, expand a product by the least and greatest indices in each nonsingleton term. Then

    ∏ᵢ(1+bᵢ) = 1 + ∑ᵢ bᵢ + ∑_{i<j} bᵢ bⱼ ∏_{i<k<j}(1+bₖ).

The interior product has absolute value one. The formula follows by telescoping twice and passes to an absolutely summable bilateral sequence. Apply it to each progression modulo n in the preceding identity. In the sum over residues the adjacent pairs give exactly Cₙ(a)=∑ⱼ bⱼ b_{j+n}, once each. All other terms have total absolute contribution at most ∑_{h≥2} ∑ⱼ |bⱼ b_{j+hn}|.

Put j₀=floor(log(|a₂/a₁|)/(2 log λ)). Since |exp(2πix)−1|≤min(2,2π|x|), one has for 0<θ≤1

    |bⱼ| ≤ 2^(1−θ) (2πλ)^θ |Na|^(θ/2) λ^(−θ |j−j₀|).

For integer D≥0 summing λ^(−θ(|j|+|j+D|)) over ℤ gives exactly λ^(−θ D)(D+1+2/(λ^(2θ)−1)). There are D+1 terms on the interval [−D,0], plus two geometric tails. Thus the orbital sum is

    n + B(a) + Cₙ(a) + O_{λ,θ}((1+n)|Na|^θ λ^(−2θn)),      B(a)=∑ⱼ bⱼ.

This retains the complex sign of the adjacent correlation. The bound uses no cancellation across distinct α.

For balanced heights y=δv with δ=λ^(−n/2) and v in a fixed compact positive interval, the rank-one Whittaker average has terms y A(α) Φ(|Nα| y²) per unit orbit, with A≪_ε |Nα|^ε for finite-image data after fixed normalizations. The number of such orbits of norm at most X is O(X) for fixed class and fixed unit subgroup. The transform Φ is rapid at infinity and O_ε(t^−ε) at zero, also after fixed Euler derivatives, in the spherical K₀ case. These bounds also hold for compactly supported smooth radial tests and their archimedean duals in the tempered principal setting, subject to the corresponding local estimate. With θ=1 the summed error is bounded by

    O_ε((1+n)y δ⁴ ∑_{orbits} |Nα|^(1+ε) |Φ(|Nα|y²)|)
      = O_ε((1+n) δ^(1−2ε)).

The implied constants may depend on d and the vector. Replacing the dual height δ/v·(1−δ²)⁻² by δ/v costs the same order by an Euler derivative, since the exact orbit sum is bounded by n. The n times the unshifted orbit-summed term is rapidly decreasing by the finite-order functional equation. Thus the remaining obstruction is a relation between the single-coordinate sums B and adjacent sums Cₙ for the original and dual vectors. A separate proof is needed to recover individual frequencies from that relation.

For even n=2N the adjacent term is particularly concrete. Replace the α generator by all its unit translates and absorb ε^N. Its two phases are exp(2πi δ α₁d₁)−1 and exp(−2πi δ α₂d₂)−1. This identity holds with no Taylor approximation, by using the first expression for bⱼ and the second for b_{j+n}. The norm factor is unchanged.

## Verified upstream estimate

[Quadratic unit orbits](claims/20261221-orbit.md) sharpens the θ=1 bound above. Rounding to the nearest integer instead of using the floor saves one factor of λ in the squared amplitude. The exact constant is (2π)² λ |Na| T(1/λ,2n). All steps through the two-test statement passed the Lean kernel replay. The estimate after summing Fourier coefficients still uses the counting and archimedean bounds stated above. The numerical control uses traces computed by integer arithmetic on one side and a bilateral sum of small exponents on the other.
