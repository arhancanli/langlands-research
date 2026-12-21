# Recovering angular twists over an imaginary quadratic field

Research draft, 20 December 2026. Working argument to audit. Neither an independently verified proof of strong Artin nor a claim to priority. The analytic hypotheses and the scope of the formal verification need to stay explicit.

## Target reduction

K is imaginary quadratic with ring O, one fixed embedding into the complex numbers and ordinary complex modulus | |. Write a(z) = diag(z,1), n(x) = [[1,x],[0,1]], w = [[0,1],[-1,0]]. Give complex ideles the normalized local absolute value |z|². Let ρ be a two-dimensional irreducible complex representation of the absolute Galois group of K with finite image. Form Π by local Langlands, with central character ω corresponding to det ρ. The complex component is spherical normalized induction of (1,1). All finite local factors are tempered and generic. Assume the completed L functions of ρ twisted by **every finite-order** idele class character are entire. The goal is to deduce entireness for arbitrary unitary character twists, hence automorphy by a GL₂ converse theorem.

Inputs to check include the standard local and global zeta integral identities, Hecke continuation and estimates, Artin formalism with a Hecke character twist, the precise converse theorem, and any weak to strong local upgrade. The finite-order hypothesis is the part for which recent external work is relevant. Do not quietly extend this hypothesis to arbitrary infinity type.

## An identity on vertical lines

Use a global trace character ψ with ψ∞(x) = exp(2πi(x+conj x)). Let W = W∞ Wf be a pure Whittaker vector for Π with spherical W∞ and any smooth finite vector. Its value at a(z) at infinity is a nonzero constant times |z| K₀(4π|z|). Use the sums

    U(g) = ∑_{α ∈ K×} W(a(α)g),
    F(x,y) = U((n(x)a(y))∞,1f),       x ∈ ℂ, y > 0.

U is left B(K) invariant, and at infinity invariant by right U(2) and by the center. After enlarging a nonzero integral ideal M the finite vector is fixed by the principal subgroup of level M, spherical away from M. Every finite translate may be used by choosing M suitably. The Fourier expansion has frequencies in a fractional ideal and polynomially bounded coefficients. For some B independent of j and h, real derivatives of total horizontal order j satisfy

    |∂ₓʲ(y∂y)ʰ F(x,y)| ≪_{j,h} y^(−B−j)       (0 < y ≤ 1),

uniformly in x. All derivatives decay rapidly at infinity. This follows by a lattice count after taking out y^(−j) and using the small and large argument bounds for v K₀(4πv) and its Euler derivatives.

For finite-order χ the Mellin transform against χ of U(a(t)) on the idele class group is the standard zeta integral with weight |t|^(s−1/2). The global functional equation makes it equal to the transform of the dual sum at 1−s against χ⁻¹. With W̃(g) = W(w ᵗg⁻¹) the latter sum, after inversion of t and reindexing, is U(w a(t)). A rational diagonal sign is harmless here. The transforms are entire and rapidly decreasing on vertical strips by the hypothesis, the archimedean gamma factors and finite local Laurent polynomial multipliers. Mellin inversion and a contour shift give

    U(a(t)) = U(w a(t)).

Indeed both sides are invariant by the complex unit circle, and the norm-one idele classes modulo this circle form a profinite group. Thus finite characters and norm powers exhaust the needed Fourier variables. This applies to every finite translate of W, including after fixing t.

For γ = [[a,b],[c,d]] ∈ SL₂(O) congruent to 1 modulo M with c ≠ 0, the identity and rational Borel invariance imply

    F(a/c, 1/(|c|²y)) = F(−d/c,y).                                      (1)

In fact γ = [[−1/c,−a],[0,−c]] w n(d/c). At the finite places γ fixes W on the right. On the input vertical line x = −d/c the last translation puts the infinite component on the diagonal. One applies the preceding identity with the finite component n(d/c)f absorbed by right translation. The upper half-space action of γ on this line gives the left side.

## Interpolation and extraction of all derivatives

Take a generator π ≡ 1 modulo M of a prime ideal outside M, with P = |π| and q = P². Such primes may be chosen in the trivial ray class. For each nonzero b modulo π choose a representative in M. Use (a,b) = (π,b) or (1,0). In either case c ranges through a full lattice coset defined by c ∈ M and bc ≡ −1 modulo a. Then d = (1+bc)/a is integral and congruent to 1 modulo M. Setting y = 1/(|a|²t) in (1) gives

    F(a/c, t|a/c|²) = F(−b/a−1/(ac), 1/(|a|²t)).                       (2)

For |c| comparable to t² with t large, (2) continues to hold to error O_A(t^(−A)) for **all complex c** and all fixed A. Indeed the difference on this annulus is smooth. Its derivatives of order k are O_k(t^(3B−k)). For the first term, derivatives of order h ≥ 1 of a/c cost O(t^(−2−2h)), those of log(t|a/c|²) cost O(t^(−2h)), and each horizontal derivative of F costs t³ beyond t^(3B). The product rule saves at least one power per derivative. For the second term one obtains O_k(t^(B−3k)). The bounds hold on any fixed enlargement of the annulus for large t. Interpolate on a fixed k by k grid of nearest lattice points in the two lattice directions. First use one-variable interpolation in one direction on the k lattice rows, then in the other. The mesh and the interpolation weights are bounded independently of t. Since the grid values vanish, the two errors are O_k(t^(3B−k)). Take k arbitrarily large.

Set r = 1/t, z = −a/c and compare (2) with the (1,0) case evaluated at the same z. Uniformly for z = r²u, 1 ≤ |u| ≤ 2, this gives

    F(−b/a+z/a², r/|a|²) − F(z,r) = O_A(r^A).                         (3)

Taylor expand to degree L in z and its conjugate at 0. The remainder is O_L(r^(L+1−B)). On the fixed annulus in u every coefficient of the polynomial is bounded by a constant depending on L times the sup norm, by finite dimensionality. The coefficient of uᵏ ūˡ contains r^(2k+2l). By taking L and A arbitrarily large we conclude, for D = ∂zᵏ ∂z̄ˡ and any N,

    DF(−b/π,r/P²) = π^(2k) conj(π)^(2l) DF(0,r) + O_N(r^N).            (4)

All integers k,l ≥ 0 are allowed. This step uses shrinking horizontal increments relative to the height in (3). It does not differentiate an unspecified pointwise error.

## The Hecke relation

Enlarge M to kill the conductor of ω. Then ω𝔭(π) = 1 by principality and the trivial archimedean component. Let α,β be the two unitary Satake roots there, αβ = 1, λ = α+β. With representatives b in M, including 0, normalized convolution gives

    P λ F(x,y) = F(πx,Py) + ∑_{b mod π} F((x−b)/π,y/P).                (5)

To see the choice of coset and sign, use the rational matrices diag(π,1) and [[1,−b],[0,π]]. Their action at infinity can be replaced by their inverses at the finite places by left B(K) invariance. Outside 𝔭 these fix the vector. At 𝔭 their inverses are π⁻¹ times diag(1,π) and [[π,b],[0,1]], a set of right compact cosets in the spherical double coset. The scalar acts trivially.

Put H(y) = DF(0,y), m = k+l, δ = πᵏ conj(π)ˡ = Pᵐ η. Differentiate (5) at x = 0. In each nonzero residue use (4) with r = Py. The zero residue remains separate. The result is

    P λ H(y) = q δ H(Py) + δ⁻¹ H(y/P) + O_N(y^N).                     (6)

The difference decays rapidly also at infinity. Hence for I(s) = ∫₀^∞ H(y) y^(2s+m−1) d×y, initially far to the right,

    (λ − η P^(2−2s) − η⁻¹ P^(2s−2)) I(s)                            (7)

extends to an entire function. Since |η| = |α| = |β| = 1, the factor can vanish only on Re(s) = 1.

## Reassembling the full twists

Remove any norm power from a unitary idele class character χ. Its infinity type can be written exp(i(l−k)θ) for k,l ≥ 0 with kl = 0. Differentiate the right infinity translate of W by n(h) at h = 0 with ∂hᵏ ∂h̄ˡ. The result W′ has W′∞(a(z)) = (2πi)^m zᵏ z̄ˡ W∞(a(z)). For each of finitely many finite idele representatives t_j modulo K× and a compact subgroup fixing the vector and character, use Wf right translated by a(t_j) to define F_j. Then

    U_{W′}(a(z),a(t_j)) = zᵏ z̄ˡ DF_j(0,|z|).

This follows from a(z)n(h) = n(zh)a(z) and right spherical invariance before differentiation. Unfolding the character integral yields a finite sum of I_j(s) times entire weights, including norm powers of t_j. The residual quotient by units is finite. The angular factor cancels. Choose finite local test vectors realizing the twisted L factors up to nonvanishing exponentials, allowing nonstandard additive conductor. At infinity the remaining integral is proportional to the Mellin transform of K₀(4πy) with power 2s+m, giving Γ(s+m/2)² times a nonvanishing exponential. This matches the complex L factor. Thus the completed twist is holomorphic off Re(s) = 1. The same argument for ρ∨ and χ⁻¹ together with the meromorphic functional equation (Brauer induction and Hecke theory) removes this last line, since it reflects to Re(s) = 0. Vertical strip bounds and the global converse theorem still need to be documented with all normalizations and hypotheses.

## Audit queue

Check proofs independently of possible priority claims. Look in particular at the translated diagonal identity, the normalizations in (5) and (7), arbitrary finite test vectors at ramified places, and converse-theorem strength. The text above is a proposed reduction. Separate arithmetic inputs, deductions on paper, numerical falsification tests and Lean-checked statements.

## Normalization checks against the literature

* [Agarwal and Krishnamurthy, §§2.1–2.3 and Lemma 3.1](https://arxiv.org/pdf/2611.02217) use exactly the w and dual map above. Their (2.5) reads Φ_v(1−s,W̃_v,χ_v⁻¹) = ε_v(s,Π_v × χ_v,ψ_v) Φ_v(s,W_v,χ_v) with Φ_v the zeta integral divided by L_v. The factor at a finite v is Laurent polynomial, identically one almost everywhere. Multiplication and the global functional equation give the required identity of the *unnormalized* integrals. For the diagonal sums their Mellin inversion lemma applies to every unitary character. Both transforms vanish for characters nontrivial on the complex unit circle by invariance. All other unitary characters are finite order times norm powers, by the finite ray class quotient after fixing an open subgroup of finite units.
* For a prescribed χ_v take the essential vector V_v for Π_v ⊗ χ_v, and W_v(g) = χ_v(det g)⁻¹ V_v(g). In (2.1) of the same paper use the trivial character on the twisted representation. The change of variable x = a/d_v (local different generator d_v) then gives Ψ_v(s,W_v,χ_v) = |d_v|_v^(1/2−s) L_v(s,Π_v ⊗ χ_v). This works even if both factors ramify.
* [Martin and Ramakrishnan, Theorem 1.4 and Proposition 1.5](https://kimballmartin.github.io/papers/comparing-artin.pdf#page=4) cite Jacquet and Langlands, Theorem 12.2, for the two-dimensional Weil representation criterion and prove the all-places upgrade. They require **all** idele class characters. Their Corollary 3.2 also supplies all characters in their own setting. An informal finite-order wording in [Martin’s survey, p. 12](https://kimballmartin.github.io/papers/rims2015.pdf#page=12) does not resolve the extra infinity types here.
* A finite-order quotient of entire functions which is entire has finite order, by the meromorphic characteristic inequality. For any fixed vertical strip choose a larger strip with absolute convergence on the right, and use the functional equation on the left. Stirling on each edge gives exponential decay of the completion. Apply Phragmén–Lindelöf to the completion multiplied by arbitrary powers of s to get rapid vertical decay throughout. This works for each fixed twist separately. No uniform conductor estimate is used.

## A second interpolation proof using rays

Fix b ≠ 0 and a permissible c₀. Take c = n c₀ for the (π,b) identity, and c′ = n c₀/π for (1,0). The two left sides as functions of real n are identical. The first identity is exact for n in 1+qℤ, and the second for n in qℤ since q/π = conj π. Each has the displayed derivative bounds in n on n comparable to t². One-dimensional Taylor interpolation on either progression therefore gives (3) for z = −π/(n c₀) simultaneously at all real n comparable to t². In particular take z = r²h v with v = −π/c₀ and any fixed h > 0. For each degree bound L use L+1 distinct h values. Invert the fixed Vandermonde matrix in h to recover each homogeneous Taylor term to any required order below the remainder. For homogeneous degree m, use m+1 permissible c₀ on distinct lines through zero. These exist since no finite union of real lines covers a full affine lattice. Dividing by conj(v)^m gives a polynomial of degree at most m in v/conj(v), evaluated at m+1 distinct complex numbers. A second Vandermonde inversion yields the individual derivatives. Constants may depend on the fixed orders and selected rays. This proof needs only one-dimensional derivative bounds on compact subintervals of (0,∞) after rescaling.

For the formal analytic calculation set f(y)=y^(m+1) H(y). After multiplication by y^(m+1)/P the defect in (6) becomes λ f(y) − η f(Py) − η⁻¹ f(y/P). Its Mellin transform has variable 2s−2, with integration against dy/y. For one chosen angular character take the same π for all finitely many ray representatives by choosing a single sufficiently deep M. The dual may use a different prime. Clearing the two meromorphic expressions with a common denominator A/B for the primal expression and ε times the reflected one puts their two expansions exactly in the hypotheses of Continuation.lean.

## Independent derivative bounds by complexifying one variable

Here is a second way to prove the crucial powers of t, also used as the input to Discs.lean. Write the Fourier series as

    F(x,y) = ∑_{α} A(α) exp(2πi(αx + conj(α)conj(x))) y |α| K₀(4π |α| y).

Absorb constants in A. The α are nonzero elements of a fixed fractional ideal. The A have polynomial growth. One way to see this at a bad finite place is to restrict W_v(a(t)) to the unit characters of a fixed finite quotient. The Laurent coefficients of the local zeta integral are the corresponding shell averages with the factor q_v^(m/2) at valuation m. The integral is a Laurent polynomial times an Euler factor of degree at most two with roots of modulus one. Thus there are finitely many negative shells and the positive averages are bounded by O((1+m)q_v^(−m/2)). Fourier inversion on the finite quotient gives the same bound pointwise. At good places use the spherical formula with W_v(1)=1. The product of (1+m) is bounded by the norm of the integral ideal obtained after multiplying α by a fixed denominator. This also proves all required support assertions. No uniformity over the set of finite vectors is necessary.

Use independent complex variables X, Y, Z for x, conj(x), y. The series converges normally in

    Re Z > 0,    |X−x₀|+|Y−conj(x₀)| < Re Z

for any real-plane point x₀ ∈ ℂ. Indeed K₀(w)=∫₀^∞ exp(−w cosh u) du for Re w>0, so |K₀(w)| ≤ K₀(Re w). Even the crude bound exp(−a)√(π/(2a)) for K₀(a), a>0, follows from cosh u≥1+u²/2. The remaining exponential exp(−2π|α| Re Z) absorbs any fixed power of |α|. On |Z| ≤ C Re Z the series has size O((Re Z)^(−B)) for 0<Re Z≤1 by summing shells of a rank-two lattice. The exponent B may be enlarged freely.

Let r=1/t, v=−π/c₀ and n₀=1/(hr²), with h>0 fixed. For any fixed length L and any real center N with |N−n₀|≤L+q, allow complex variation |n−N|≤c/r. For r small, |n| and N are comparable to r⁻². In the common left side of (2) take

    X=−v/n,   Y=−conj(v)/n,   Z=|v|²/(r n²).

Then |X−X(N)|+|Y−Y(N)| ≪ c r³, Re Z is comparable to r³, and |Im Z| ≪ c r⁴. The two right sides have X=v/n or X=−b/π+v/(π²n), with Y given by conjugating the constants alone, and Z=r or r/P². Thus the same variation bound suffices. Take c>0 small depending on the fixed ray and h. The disk is strictly inside the domain of normal convergence and the difference has size O(r^(−3B)). Cauchy bounds its kth derivative at N by O_k(r^(k−3B)). In (3), complexify h in exactly the same way, keeping r²hv and r²h conj(v) as the independent increments. A disk of radius c/r around any h in a fixed bounded real interval then stays in the domain and gives derivatives O_k(r^(k−B)). These are the precise estimates for the one-dimensional Taylor argument at both stages.

## What the Lean theorem checks

Run ./check_angular.sh. Its last target is QV.Angular.angular_criterion in AngularCriterion.lean. The conclusion is existence of an entire g with g B = A, given a common entire denominator B which is nonzero somewhere, an entire numerator A and two half-plane expansions of this quotient. The reflected expansion may have an entire factor ε. Use the product of the two Brauer denominators to clear both expressions. Both half-planes have the same adjustable cutoff T, which can be enlarged as needed.

The data Classes supply finitely many moments with entire weights. Each ClassData supplies a derivative D, its large- and small-height estimates, the differentiated Hecke identity, and data for every nonzero residue. Each Residue supplies a one-parameter sequence of nonparallel directions, the exact progression identities, disk bounds and Taylor coefficient identifications. For k+l=m take j=k, z=−π/c₀, u=qθ for θ nonreal integral. Use U(r,x)=F(x,r), V(r,x)=F(−b/π+x/π²,r/P²), W(i,r,n)=F(−vᵢ/n,|vᵢ/n|²/r), and the discrepancy V−U in RaySystem. Set a(m,j,r) to its zʲ z̄^(m−j) coefficient. For the target jet the constant is (k! l! δ²)⁻¹. The code derives flatness, all powers of P in the normalized recurrence, holomorphy of the error Mellin transform, the possible zero line, and removal of poles. No finite sampling replaces a universal hypothesis.

The code does **not** construct Π from ρ, prove the Whittaker bounds and identities for Π, verify the external holomorphy reports, formalize the global converse theorem or check categorical or other branches of Langlands. Connecting the abstract Lean hypotheses to those objects remains a paper argument. [Popa, complex case and Appendix (A.2)–(A.3)](https://www.imar.ro/~apopa/whitform.pdf) confirms the archimedean Bessel normalization, with J in that paper denoting the decaying solution of the modified Bessel equation.
