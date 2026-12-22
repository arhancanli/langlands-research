# The compact Arthur filtration and spectral projections

[Manuscript](projection.pdf) · [Source](projection.tex) · [Selected Lean statements](../projection.roots) · [Exact controls](../check_projection.py)

## What the comparison would give

[Theorem 1](projection.pdf#page=2) addresses [Gaitsgory, Lafforgue and Raskin, Conjectures 3.1.7, 3.3.2, 3.3.3(a,b) and 3.3.9](https://arxiv.org/abs/2603.26925). Its scope is split connected semisimple groups, smooth projective geometrically connected curves of arbitrary genus and everywhere hyperspecial level, under [Assumption 1.1 of the rationality preprint](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Rationality-of-the-Canonical-Unramified-Arthur-Filtration-September-24-2026/paper.pdf). These are related assertions about one comparison. This is an unrefereed argument. The recent inputs and the application to geometric traces need close review.

The first comparison identifies the compact functions lying in each closed spectral sum. The second shows that their Hilbert closure is the whole sum. The third lifts every discrete vector back to the locally finite part of the corresponding compact quotient. The draft treats every retained geometric component, including overlaps between their local spectra. It uses neither the earlier localization argument nor a conjectural cusp formula.

[Corollary 9](projection.pdf#page=9) would count the multiplicity at a simultaneous spherical character by all elliptic pairs giving that character. This step also uses [the unramified Arthur–Ramanujan preprint, Corollary 2.5.5](https://arxiv.org/abs/2612.29494) and [the full-support theorem in its geometric range](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Restricted-Geometric-Langlands-Equivalence-in-Positive-Characteristic-September-24-2026/paper.pdf). It does not distinguish the cuspidal and residual lines.

## Most important points to check

1. In [§2](projection.pdf#page=2) compare the convolution and duality conventions to [the bilinear support theorem, §6](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Rationality-of-the-Canonical-Unramified-Arthur-Filtration-September-24-2026/paper.pdf). The opposite compact test spans independently. The matrix argument uses its complex conjugate in the Hilbert inner product.
2. In [Lemma 4](projection.pdf#page=5) check the equivariant dual of each thickening in the graded category, its compatibility with completion, and the restriction to a smooth orbit. The tangent factor, determinant shift and parity must reproduce precisely the finite stages of the supported calculation. A conormal series in this convention can diverge.
3. In [Lemmas 2–3 and Proposition 5](projection.pdf#page=3) check finite generation over a single spherical algebra against [Xue, Proposition 1](https://epiga.episciences.org/6572). Total variation of finitely many test measures need not control the full Hilbert norm. The proof cuts off the large errors after pointwise recovery in finite-dimensional fibers.
4. In [Proposition 8](projection.pdf#page=7) verify the cyclic transport on the top orbit and multiplication against every opposite compact input. The finite group acts on the orbit coefficient before averaging. Only the preimage of a point up to Haar-null sets is needed. The argument allows several components and parameters at one atom.

## Reproduction

After the [repository setup](../README.md#reproduce-the-proofs), run

~~~sh
./check_projection.sh
python3 -I check_projection.py
~~~

The [kernel report](../projection-report.txt) replays 25 statements. They cover the subsequence and cutoff argument, uniform convergence of the character series from bounds on eigenvalues, a finite twisted trace computation, and finite-dimensional image and module facts. The proofs of the trace formulas, their geometric application, the direct-integral construction and the identification of the automorphic spaces remain paper arguments.

The [controls](../projection-controls-report.txt) compare symmetric powers with the exterior-power recurrence on 424 signed multisets. They test twisted indicators at 1,584 subset-element pairs and compare the cut and uncut errors in a degenerating frame.
