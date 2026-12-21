# The principal component and the rational function field

[Manuscript](principal.pdf) · [Source](principal.tex) · [Lean statements](../principal.roots) · [Exact calculations](../check_principal.py)

## What is being proposed

The comparison asks which compact functions project to a given collection of Arthur summands. The question involves the actual projection kernels. A dimension count cannot determine them.

* [Theorem 1 and Corollary 2](principal.pdf#page=2) propose the comparisons of [Gaitsgory, Lafforgue and Raskin, §3.3](https://arxiv.org/abs/2603.26925) for every split connected semisimple group over the rational function field, at everywhere hyperspecial level, under the cited [geometric](https://arxiv.org/abs/2508.02237) and [orbit-trace](https://arxiv.org/abs/2612.29494) hypotheses.
* In positive genus the result concerns the component with trivial geometric semisimplification. It gives the full comparison on that component if the determinant $D$ of one minus Frobenius on first cohomology with adjoint coefficients is generically nonzero on each component of every shifted family. One sufficient condition is that no normalized eigenvalue on the first cohomology of the curve is a root of unity.
* [Theorem 3](principal.pdf#page=2) gives vanishing ideals for the localized filtration in all genera. [Corollary 14](principal.pdf#page=11) needs the determinant condition only on the orbits in the quotient. In particular the regular quotient on the specified component maps isomorphically to a space of dimension equal to the order of the center of the dual group.

## Checks for a referee

1. Check [§§2–3](principal.pdf#page=3) at curves without a rational point. The high-degree identity recovers ordinary characters. On the projective line the triangular induction uses a place of degree one.
2. In [Proposition 9](principal.pdf#page=5), check the isomorphism on derived arithmetic stacks after localization. Geometric unipotent monodromy must be eliminated even for nonsemisimple Weil systems. The map on degree-two cohomology uses characteristic zero. The subsequent argument needs compatibility with the coefficient action on the trace.
3. Check the [scalar projector and density](principal.pdf#page=7) against [Kazhdan and Okounkov, Theorems 2, 3 and 5](https://arxiv.org/abs/2203.03486). The identity for the special packet alone cannot establish the spectral measure class. The proof also tests the density on the shifted slice and the centralizer.
4. In [§§6–7](principal.pdf#page=9) check the use of every component of the centralizer. The passage from localization to a global assertion needs injectivity of multiplication by the determinant on each relevant graded piece. A family contained in its zero set escapes this argument.

## Reproduction

Use the [repository setup](../README.md#reproduce-the-proofs) and run

~~~sh
./check_principal.sh
python3 -I check_principal.py
~~~

The 20 selected Lean theorems cover the high-power identity, fixed vectors on subquotients, weight and finite-order tests, the scalar cancellation given the Weyl sum, a split projection on a line and passage through a filtration. The application to the stacks and automorphic spaces is a paper argument requiring independent review.

The finite controls check 55,814 Weyl chambers across eight root systems at regular finite-field values. For $E_7$ and $E_8$ they check the outer sum over 56 and 240 parabolic cosets, respectively. They also test 2,305 high-power reconstructions and 5,040 weight cases.
