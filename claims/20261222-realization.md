# Unramified realization and the Whittaker coefficient

[Paper, 11 pages](realization.pdf) · [TeX](realization.tex) · [Selected theorems](../realization.roots) · [Finite checks](../realization-controls-report.txt)

## What the argument would give

For split connected reductive target groups on a smooth projective curve over a finite field, assume the characteristic conditions of [the full restricted equivalence, regime A](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Restricted-Geometric-Langlands-Equivalence-in-Positive-Characteristic-September-24-2026/paper.pdf). The target has hyperspecial level at every place. No central lattice is imposed.

* [Theorem 1](realization.pdf#page=1) proposes a nonzero automorphic eigenfunction for every semisimple unramified Weil parameter, including nonunitary twists. The full eigencondition uses a specified transpose of the geometric excursion algebra. It agrees with ordinary spherical convolution.
* [Theorem 2](realization.pdf#page=2) gives the proposed transfer along an algebraic homomorphism of dual groups. A source with level is also allowed if the selected Weil lift becomes everywhere unramified after composition. It makes no assertion of a square-integrable or cuspidal target.
* [Proposition 6](realization.pdf#page=4) characterizes the closed locus on which a nonzero eigenfunction with zero vacuum Whittaker coefficient exists. The test asks for a common vector in the adjoint representation transforming by $q^{\deg w}$ for all Weil elements. A separate test at one place only certifies the complementary open when its determinant is nonzero.
* [Theorem 9](realization.pdf#page=7) gives the unique normalized family on that open with a denominator bound uniform in the bundle. Coefficients may include nilpotents.
* [Proposition 10](realization.pdf#page=8) shows why counting the lengths of the graded fibers is only an upper bound. Their sum reaches $2^a$ in a family on the projective line with an actual joint eigenspace of dimension one.

## Where the inputs enter

This proof is independent of the proposed Hilbert multiplicity formula. It uses [the vacuum comparison](https://arxiv.org/abs/2603.26925), [the orbit filtration and line bundle calculation](https://arxiv.org/abs/2612.29494), and [the excursion algebra](https://arxiv.org/abs/2602.11343). Full support is essential for existence at every parameter. Check the zero-orbit injection, the shifted action on each graded term, the finiteness of the corresponding morphisms and the use of the Chevalley involution under transposition.

[Hu, Propositions 5.5 and 6.11](https://hexagonmath.org/pdf/2611.00398v1) supplies finite generation before a central quotient and the one-place automorphy criterion. Compare [Bernstein and Lapid, Section 9](https://arxiv.org/abs/1911.02342) and [Xue, Theorem 3.6.7](https://epiga.episciences.org/6572). The latter is applied after a degree twist and a quotient at one good place. The source argument selects an ordinary Hecke-compatible lift and need not identify all excursions from different constructions.

The new steps to check most closely are the construction of the equivariant triple, the lifting of the diagonal by positive-weight conjugations, the support of the quotient by the vacuum, the bound for the denominator on all compact functions, and the handling of a nonreduced fiber. The paper is an AI-assisted research draft for independent review.

## Reproduction

After the [repository setup](../README.md#reproduce-the-proofs), run

~~~sh
./check_realization.sh
python3 -I check_realization.py
~~~

The [Lean report](../realization-report.txt) checks 18 results. [UrEigen](../UrEigen.lean) handles dual eigenfunctionals by support. [UrFiltration](../UrFiltration.lean) gives the support test with a vanishing coefficient and the denominator bound. [UrJet](../UrJet.lean) proves existence, uniqueness and base change for normalized families after a denominator becomes a unit. [UrShift](../UrShift.lean) implements the group identities after a compatible triple has been found. The [exact examples](../check_realization.py) include separate tests of split and nonsplit extensions.

These selections leave the geometric and automorphic inputs, their compatibility, the construction of an adapted triple in an arbitrary reductive group, and the full theorems to mathematical review.
