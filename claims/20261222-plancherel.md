# Joint spherical multiplicities from Arthur parameters

[Manuscript, 15 pages](plancherel.pdf) · [TeX](plancherel.tex) · [Lean statements](../plancherel.roots) · [Finite controls](../plancherel-controls-report.txt)

## Proposed result

[Theorem 1](plancherel.pdf#page=2) describes the joint spherical Hilbert representation on a smooth projective curve over a finite field. The scope is split connected semisimple groups with hyperspecial level everywhere under [Assumption 1.1 of the unramified rationality paper](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Rationality-of-the-Canonical-Unramified-Arthur-Filtration-September-24-2026/paper.pdf). It uses [the restricted equivalence with full support](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Restricted-Geometric-Langlands-Equivalence-in-Positive-Characteristic-September-24-2026/paper.pdf) in that range. The manuscript is a proposed proof for independent review.

There is one scalar function space on the global pure parameter space. The [generic count](plancherel.pdf#page=12) is an explicit ratio of finite group orders for each family of parameters. Equal images add. A family crossing a different one on a set of measure zero supplies no extra multiplicity for the latter there. The [example over the field of five elements](plancherel.pdf#page=13) exhibits a shared local value of a reflection and a rotation. The [transfer corollary](plancherel.pdf#page=14) concerns support and distinguishes an eigencharacter from a continuous spectral point.

## Checks most likely to affect the conclusion

1. [Lemmas 2–3](plancherel.pdf#page=3) identify the compact quotient with pure Weil extensions. Check the geometric monodromy group inside each frame and the unipotent part of its cyclic holonomy. The change of reference extension must preserve the quotient measure.
2. [Lemma 4](plancherel.pdf#page=5) uses a conjugation map of equal-dimensional manifolds and an effective finite normalizer. Check the orientation argument for components acting nontrivially on the torus.
3. [Lemma 5 and Proposition 6](plancherel.pdf#page=6) use [the sign theorem of Gaitsgory, Lafforgue and Raskin](https://arxiv.org/abs/2612.29494), especially their Sections 8.1 and 8.2. The comparison requires the same normalized Frobenius on weight minus one, and ordinary Clifford implementers. The quaternion calculation shows that a nontrivial obstruction can hide entire classes.
4. [Proposition 8](plancherel.pdf#page=8) uses several places at once in the bilinear trace calculation of the rationality paper. Check the common normalization and the insertion signs around each cycle. A single-place formula at all places would not establish the joint formula.
5. [Lemma 9](plancherel.pdf#page=10) needs the orbit lifts to generate on both sides of the pairing. Compare the two operations on a thickening with the [projection argument](20261222-projection.md). Duality on the opposite input and complex conjugation of functions play separate roles.
6. [The matrix of measures](plancherel.pdf#page=11) has to recover the maximal spectral type as well as the ranks. Check the countability and simultaneous full-measure claims and the removal of exceptional intersections in Theorem 10.

The result specifies a unitary equivalence class. It leaves open a canonical isometric transform, compatibility with the entire excursion algebra, cuspidality within the discrete space, and general ramified multiplicities.

## Reproduction

After the [repository setup](../README.md#reproduce-the-proofs), run

~~~sh
./check_plancherel.sh
python3 -I check_plancherel.py
~~~

The [kernel report](../plancherel-report.txt) covers 16 selected results. [PlTwist](../PlTwist.lean) and [PlValues](../PlValues.lean) prove the freeness and continuous interpolation steps under their stated hypotheses. [PlMixed](../PlMixed.lean) proves the rank computation with two arbitrary surjective evaluation maps. [PlDegree](../PlDegree.lean) treats consecutive powers and the finite quotient count.

The [independent finite calculations](../check_plancherel.py) use exact arithmetic. They test signed cancellation, every automorphism of a quaternion double cover, exceptional torsion coincidences, symmetry factors, the two rational signs in the curve example, and an atom inside a continuous image. Neither the Lean selections nor the examples establish the geometric inputs or the theorem as a whole.
