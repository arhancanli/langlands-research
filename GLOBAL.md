# Even icosahedral test and a precise obstruction

The global objective is automorphy. The example is the conductor 1951 entry of [Doud and Moore, Table 1](https://arxiv.org/pdf/math/0405534#page=7). [Booker 2003](https://annals.math.princeton.edu/2003/158-3/p11) shows that finitely many poles suffice for automorphy of a two-dimensional irreducible complex Artin representation over Q. [Booker 2006, §2, especially (2.10)](https://arxiv.org/pdf/math/0507502#page=10) explains an alternative via the three-dimensional adjoint and a converse theorem using twists. The recent [conductor 1951 discussion](https://mathoverflow.net/questions/515844/can-a-pole-of-the-even-icosahedral-l-function-of-conductor-1951-hide-on-a-ze) motivates checking both routes. The reductions below use no assumption that its purported numerical matches give a theorem.

## The field

The defining polynomial is x⁵ − x⁴ − 780x³ − 1795x² + 3106x + 344. check_a5.py computes its polynomial discriminant exactly with a Sylvester determinant. It is 1951⁴ times 136178². This identity alone does not establish the field discriminant. Five disjoint sign changes prove total reality. The program tests good reductions for an irreducible quintic and two linear factors times an irreducible cubic. The first forces a 5-cycle, the second a 3-cycle. The square discriminant puts the group inside A₅. A subgroup of order divisible by 15 must have order 15, 30 or 60. Order 15 forces a normal Sylow 5-subgroup but its normalizer in A₅ has order 10. Index two contradicts simplicity of A₅. This identifies the projective group. The specific two-dimensional lift and its conductor are separate inputs.

## Adjoint test

At an interior point of the critical strip, take signed orders of the five A₅ Artin functions in dimensions 1, 3, 3, 4, 5, denoted by t,b,c,d,e. Twist every constituent by the same Dirichlet character. A positive order means a zero. Artin formalism and the seven induced rows in Booker give nonnegative integers

    t, e, U=t+d, R=b+c, P=b+d+e, W=c+d+e, S=b+c+d.

For the two degree-12 rows use induction from distinct nonconjugate primitive characters of a cyclic subgroup of order 5. U is induced from the trivial character on A₄, e from a nontrivial character on its cyclic quotient, R from the sign on the order-10 normalizer, S from the sign on an order-6 subgroup. check_a5.py verifies all of these class functions on every element using exact cyclotomic arithmetic. Tensoring induction with a character of the ground field preserves each identity. The analytic input here is holomorphy of the one-dimensional Hecke factors in the open strip. The Lean file only treats the signed-order arithmetic.

For b = −k with k positive, the following hold simultaneously.

    W = P + R + 2k,     U + e = t + P + k,
    t + 3b + 3c + 4d + 5e = 4k + t + 3R + 4P + e.

Consequently it suffices to prove W ≤ P+R **only at multiple zeros of W shared with U or e**. Here the letters also denote the corresponding functions when discussing their zero sets. This formulation allows multiple zeros elsewhere. The exact order bound for the regular representation is 4k, attained only at (0,−k,k,k,0). That vector satisfies every row, so positivity of all induced orders alone cannot close this proof. It is a feasible vector, not an observed pole. Interchanging b,c swaps P,W. No claim of novelty is made.

A useful analytic formulation is to compare the zero divisor of the product of the P and R functions to that of W on small contours isolating the shared zeros. The difference of the corresponding argument-principle counts is twice the signed order of b. Uniform control at all heights and for the needed twists is missing. A verified finite search cannot supply that control. A viable proof needs a new input about the correlation of these three distinct induced functions, or an independent construction of the automorphic representation. Avoid assuming simplicity of every Hecke zero. Even a proof of this filtered inequality would still require the applicable GL₃ converse theorem and the adjoint descent with all their hypotheses.

## Direct test

For the four faithful binary icosahedral constituents use orders x,y,z,w in dimensions 2,2,4,6. The remaining five rows of (2.10) are w, C=z+w, U=x+C, V=y+C, R=x+y+w. If x=−k, then V+w=2k+U+R and C≥k. Either w≥k or V>k and y,z are both positive. The vectors (−1,0,0,1) and (−1,1,1,0) pass all five tests. In particular, studying the degree-six zeros alone misses a possible obstruction. Booker's finite-poles criterion concerns the two-dimensional function. It cannot be applied directly to the three-dimensional adjoint.

## Update on 20 December 2026

[Baiying Liu, Theorem 1.1](https://arxiv.org/abs/2612.28560) reports Artin holomorphy over number fields. [Rubinstein’s status page](https://math.uwaterloo.ca/~mrubinst/alpoge_41_statements/) also discusses formal work on this question. These inputs have not been replayed here. On accepting the finite-image holomorphy result, [Booker’s theorem](https://annals.math.princeton.edu/2003/158-3/p11) applies directly to a two-dimensional irreducible complex lift over Q, including the stated test once its hypotheses are established. Keep the signed-order checks as independent reductions. The new question in ANGULAR.md is how to handle Hecke characters of infinite order over an imaginary quadratic field.

## 21 December 2026, 13:21 Dubai

[Goel, Theorems 4.2 and 4.3, 20 December](https://hexagonmath.org/pdf/2612.05101v1#page=14) reports holomorphy for the twisted Artin functions and strong matching in ranks two and three over imaginary quadratic fields. The argument realizes the one angular component left after a norm shift via a CM elliptic line, using [Chen's preprint, Theorem 1.3 and §§12–13](https://hexagonmath.org/pdf/2612.04779v1#page=47). The reported result overlaps the application of angular.pdf and includes rank three. The converse using only finite-order twists for more general generic data is a separate assertion. We have not audited the full geometric input. The dates on the outside work precede this project.

There is a sharp restriction on this line of attack. On a real quadratic field take a character with distinct real logarithmic frequencies t₁,t₂. Its pullback by the norm of any finite extension K has exponent tᵢ at every archimedean place over i, with absolute values normalized by local degree. Both sets of places are nonempty. A common norm shift cannot kill both values. In a unitarized pure algebraic character the exponents on the positive real rays are zero. Algebraic powers and absolute value normalization cannot introduce a nonzero imaginary exponent. Thus a finite extension, finite twist and single norm shift cannot directly supply a character of Goel's form. The unramified twists in [Li and Zhang](https://arxiv.org/pdf/2612.25674#page=1) still need these exponents.

The recent [Masullo trace comparison by Liu](https://hexagonmath.org/pdf/2612.03173v1#page=3) has the finite-order restriction over arbitrary number fields. The [listed unresolved proof steps](https://github.com/mccorvie/riemann-masullo/issues/7349) make it inappropriate here to rely on a general unitary-character extension. The obstacle in mesh.pdf remains the accumulation of pole sets of the separate frequency families. For the signed descent problem in five.pdf, all automorphic descents in a cyclic fibre have critical-line zeros if the Artin factors do and the complete base change product agrees. This alone cannot assign those zeros to a particular descent.
