# When Hecke operators generate the excursion algebra

[Paper, 11 pages](generation.pdf) · [TeX](generation.tex) · [Selected theorems](../generation.roots) · [Finite checks](../generation-controls-report.txt)

## What the classification says

Fix any finite field and an auxiliary prime of different characteristic. [Theorem 1](generation.pdf#page=1) proposes an exact answer for connected reductive targets. Over every smooth projective geometrically connected curve the global Hecke algebra generates the arithmetic excursion algebra exactly for targets whose compact form is acceptable. The derived group must be a direct product of special linear, symplectic, odd special orthogonal, G₂ and SO₄ groups. The central quotient matters.

* [Lemma 5](generation.pdf#page=3) computes the full local ring using the fixed geometric system and a formal exponential twist by the degree. Check the closed orbit, the normal representation, and the comparison of the invariant ideal filtration with powers of the maximal ideal.
* [Theorem 6](generation.pdf#page=4) addresses arbitrary targets, including several systems with identical Hecke values. The coefficients must be evaluated simultaneously on the joint monodromy group. A value at a point does not see the difference between a cusp and its normalization.
* [Proposition 8](generation.pdf#page=5) bounds the number and degrees of polynomials needed in the simultaneous test. Cayley–Hamilton uses the same formulas in every slot.
* [Section 4](generation.pdf#page=5) reduces to derived factors and computes the invariant rings. The most sensitive cases are the two-dimensional weight spaces for G₂ and the Weyl stabilizers at torsion points.
* [Lemma 9](generation.pdf#page=9) realizes finite witnesses over the specified field, even after an arbitrary extension of constants. It uses [Rungtanapirom, Theorem A](https://arxiv.org/abs/1709.01835) and [Poonen, Theorem 1.1](https://arxiv.org/abs/math/0204002).
* [Corollary 10](generation.pdf#page=10) identifies the rational model in the positive cases. It uses the Frobenius-character normalization. Applications to automorphic functions have to account for the scalar in the Satake isomorphism.

## Dependencies and limits

The global inputs are [Gaitsgory, Lin and Reeves, Theorems 3.7.2, 4.4.2 and 5.1.2](https://arxiv.org/abs/2602.11343v2) and [Yu, Theorem 1.1](https://arxiv.org/abs/1806.06316v6). The former provides the general linear case. The latter classifies compact groups and exhibits the problem with free-group word invariants for SO₄. The proposed extension uses arithmetic local systems. This AI-assisted proof draft awaits independent mathematical review.

## Reproduction

After the [repository setup](../README.md#reproduce-the-proofs), run

~~~sh
./check_generation.sh
python3 -I check_generation.py
~~~

The [local calculation](../GenLocal.lean) proves the implication from density, regularity, generation in the truncated ring and a kernel inclusion to local surjectivity. [Small torsion](../GenTorsion.lean) and [signed permutations](../GenWeyl.lean) handle the two rotation orders and distinct stabilizers. [Invariant calculations](../GenInvariants.lean) recover both linear coordinates from any two distinct axes and prove the algebra statement for simultaneous negation. The [kernel replay](../generation-report.txt) covers these 31 statements. Geometric inputs, character computations and the full classification remain on paper.

[Independent finite controls](../check_generation.py) enumerate every subgroup of the two-dimensional n-torsion torus for each n through 36 in each group, using integral lattices and exact ranks of Reynolds averages. They also check the exterior square, the trace recurrence and the interpolation formulas. Negative controls remove a quadratic generator, split a doublet and replace the local algebra by a cusp.
