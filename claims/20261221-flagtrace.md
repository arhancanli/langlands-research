# Flags in the trace of Eisenstein series

[Manuscript](flagtrace.pdf) · [Source](flagtrace.tex) · [Lean statements](../flagtrace.roots) · [Finite controls](../check_flagtrace.py)

When a compactly supported test function is induced from a Levi subgroup, what part of its character can survive in the quotient of the orbit filtration starting at a given Arthur orbit? [Theorem 1](flagtrace.pdf#page=2) proposes an answer in terms of flags preserved by the entire parameter. The map retains information about generalized characters of the inducing space even though one of the operators used to detect them acts only before the flag is forgotten.

## Proposed consequences

* In split odd special orthogonal and symplectic groups, the flag condition uses one closed point. On the unit circle it tests the square of a determinant, which suffices in the [translation argument](20261221-bridge.md).
* In arbitrary split semisimple type the full excursion character distinguishes systems. [Theorem 2](flagtrace.pdf#page=2) would give independent square-integrable spherical functionals for the elliptic Arthur parameters under the geometric inputs. It gives a lower bound even when distinct parameters give the same spherical character.
* The [comparison corollary](flagtrace.pdf#page=16) for the two families also requires the reverse multiplicity bound in all ranks up to the rank in question. A separate [discrete calculation](20261221-discrete.md) proposes such a bound using a [cuspidal rule](20261221-strings.md). Independent review of these inputs is pending.

## Questions for review

1. Does the pointwise comparison on highest-line coefficient maps hold over the algebraic closure with the indicated constructible kernels? The paper spells out its use of [Gaitsgory and Raskin, §9.2](https://arxiv.org/abs/2508.02237) and [the description of the partially enhanced functor](https://arxiv.org/abs/2409.07051). The ordinary functor comparison alone would be insufficient.
2. With the generic reduction retained, does the extremal open give the claimed space of maps for every tensor word? Check the inverse modification, the signs and the descent under cyclic permutation of the geometric points. These enter the proposed construction of the Frobenius-compatible lift in §6.
3. Check the linearity in the deformation to the normal cone in §3. The proof takes finite cones before passing from the complete filtration to the original trace. In the passage to ordinary functions it uses the composite on the source ideal, without requiring the first arrow to be spherical linear.
4. Check the weight argument for nonsplit Weil systems and the use of the square-integrability criterion with the chosen transpose convention. The lower bound uses the excursion algebra on compact tests only.

## Reproduction

With the [repository prerequisites](../README.md#reproduce-the-proofs) run

~~~sh
./check_flagtrace.sh
python3 -I check_flagtrace.py
~~~

The 13 selected Lean results include the passage through a filtered intermediary and the highest-weight calculation. They do not establish the categorical lift, the primary decomposition of automorphic functions, or the comparison conjectures.

The finite checks include 19,683 quotient vectors over the field of three elements, 304,960 graded subspaces over the field of five elements and 50,832 truncated local frames up to irrelevant lifts for general linear groups in dimensions two and three. Of the subspaces, 2,472 were stable under raising. The 204 with determinant weight zero among those were exactly the ones also stable under lowering. The quotient examples include a final map which cannot intertwine any scalar action. Removing the condition on the ideal or the injectivity of the shifted intermediate operator gives failures in this example.
