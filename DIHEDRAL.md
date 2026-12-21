# An independent numerical test of the imaginary quadratic argument

Use a Python environment with NumPy and SciPy and run `python3 -I check_dihedral.py`. The recorded execution in dihedral-report.txt used NumPy 2.5.5 and SciPy 1.18.1. All sums use floating point. The small residuals are tests, with no rigorous truncation error claimed.

Write K = ℚ(i). The cubic T³−T−1 is irreducible by the rational root criterion, with discriminant −23. Its splitting field has group S₃ and quadratic resolvent ℚ(√−23), so restriction to K preserves S₃. Use its irreducible two-dimensional standard representation. At 23 inertia is a transposition, with a trivial invariant line, and 23 is inert in K. At all other rational primes the Frobenius cycle type is given by reduction of the cubic. The coefficient generator computes the sign by the quadratic character modulo 23 and tests complete splitting by reducing Tᵖ−T modulo the cubic. The trace is squared and reduced by twice the determinant at inert primes of K. If a split p divides n=a+bi, the two ideal valuations have sum vₚ(a²+b²) and minimum vₚ(gcd(a,b)). This determines the product of their local coefficients independently of their order.

With the different 2i and global trace character, the Fourier series to test, up to one common constant, is

    F(x,y)= y ∑_{n ∈ ℤ[i], n ≠ 0} a((n)) K₀(2π|n|y) exp(2πi Im(nx)).

A derivative ∂ₓᵏ ∂x̄ˡ multiplies the summand by (πn)ᵏ(−πn̄)ˡ. Here π in the Bessel and derivative constants denotes the real circle constant. Use the prime generator 3+2i in the Hecke action. Its norm is 13, its trace is −1 and its determinant is +1. The example uses the larger Γ₀(23) invariance with lower-right entry in the kernel of the central character at 23. This explains why the test need not demand a generator congruent to one modulo the entire level. The general argument may use a deep principal subgroup throughout.

The test compares (1), the differentiated (5) at two noncentral points and six derivative orders, the Fricke relation at the cusp 0, and a degree-four angular twist. A negative control deliberately conjugates the phase on the residue sum. For the last test Mellin integration of ∂ₓ⁴ F(0,y) with weight y^(2s+3) d×y gives

    π^(−2s) Γ(s+2)² ∑_{(n)} a((n)) (n/|n|)⁴ |n|^(−2s).

The sum uses one representative per ideal. On the integral side the tail below 1/√23 is reflected by the Fricke substitution using the fourth conjugate derivative. On the sum side all Gaussian ideals through the norm cutoff are used. The tested point 4+0.25i is well inside the domain of absolute convergence. The experiment cannot check holomorphy in the critical strip.

## Lower translates

For π₀=3+2i and u=23b/π₀ with 1≤b≤12, evaluate the finite lower translate in two ways. At infinity it is the action of l(−u). Choose j with 23bj ≡ −1 mod π₀. Then [[(1+23bj)/π₀,j],[23b,π₀]] l(−u)=[[1/π₀,j],[0,π₀]]. The left factor belongs to Γ₀(23) with trivial nebentypus value. Independently the Fricke involution conjugates this lower translate to translation by b/π₀. Both methods give the same pure derivative at zero. For the scaled derivative f(y)=y^(k+1) Dₖ F(0,y) compare the mean translated difference to

    −q/(q−1) (f(y) − λ z f(y/√q) + z² f(y/q)),   z=(conj(π₀)/√q)^k.

The rational factor is the mean of the dual local additive character minus one on the units. The polynomial is the reciprocal of the reflected Euler factor in LOWER.md. The wrong-phase control conjugates z and is required to disagree. See the last line of dihedral-report.txt.
