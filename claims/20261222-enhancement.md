# A global triple on the Hilbert spectrum

[Manuscript](enhancement.pdf) · [Source](enhancement.tex) · [Lean statements](../enhancement.roots) · [Exact controls](../check_enhancement.py)

## Proposed result

[Theorem 1](enhancement.pdf#page=2) addresses a split connected semisimple group over a global function field at arbitrary full finite level. For each joint character of the unramified spherical operators on the entire Hilbert space it proposes at least one occurring excursion character above it whose Weil parameter admits a global Arthur enhancement. The claim includes continuous spectral values and limits. It fixes one complex realization and imposes no bound on the characteristic.

The factorization would hold on the whole Weil group. The parameter includes the action of geometric monodromy. The proof does not select every possible excursion character over the same spherical values. It gives no multiplicity count or ellipticity assertion.

The main external sources are the preprints [Global Arthur Enhancements of Cuspidal Excursion Parameters](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Global-Arthur-Enhancements-of-Cuspidal-Excursion-Parameters-October-5-2026/manuscript.pdf) and [Ramanujan–Arthur Decompositions of Cuspidal Functions at Full Finite Level](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Ramanujan-Arthur-Decompositions-of-Cuspidal-Functions-at-Full-Finite-Level-September-24-2026/paper.pdf). The first supplies extensive local comparisons and the method of testing by flags. Its theorem addresses a specified cuspidal character. The argument here changes how the character is imposed. See [the spectrum draft](20261222-spectrum.md) for the common diagonal and an example showing the gap between a diagonal and a common triple. These arguments and their recent inputs require independent review.

## Critical steps

1. [Proposition 4](enhancement.pdf#page=4) detects a single compact function in simple quotients at every finite set of test places for almost every spherical character. Check compatibility of the matrix measures between levels. Without simplicity, the vanishing of the composites through a bad flag need not annihilate the bad term itself.
2. [Lemmas 5–7](enhancement.pdf#page=5) keep the cyclic algebra over the good Hecke operators. The invariant tuple functions must agree with [Xue's operators on the entire compact space](https://epiga.episciences.org/6572), including before any eigenvalue is imposed. The choice of places removes valuation factors before applying Chebotarev.
3. [Propositions 8–9](enhancement.pdf#page=8) adapt the lower bound and the cyclic comparison. Check the full spherical actions at the fixed auxiliary places as commuting actions on complexes. The chosen sheet is taken on the target after étale base change. The class of the original function need only survive in the specified quotient.
4. [Lemma 10 and Propositions 11–12](enhancement.pdf#page=11) address specialization. The centers of the slices change with the number of places. A single ring on the fiber controls all the cohomology groups of the Koszul complex. Successive tensor tests handle those groups in order. The proof needs the derived pullback at each field point and the top-degree cokernel calculation on the same list of places.
5. [Lemma 13](enhancement.pdf#page=13) uses [the finite morphism theorem for character varieties](https://arxiv.org/abs/2304.10135) and closed conjugacy orbits. Check that the tuple conditions are closed before projection to the spherical spectrum and that the projected loci contain the relevant limit points.

## Reproduction

After the [repository setup](../README.md#reproduce-the-proofs), run

~~~sh
./check_enhancement.sh
python3 -I check_enhancement.py
~~~

The [kernel report](../enhancement-report.txt) covers 15 results. They include the composition argument for natural transformations on distinguished triangles, the uniform choice of blocks through a tower of triangles in varying categories, survival under a simple quotient, the topological argument for common conjugation and dense extension, and the norm identity. The construction of the geometric tests, identification of the complexes and automorphic inputs remain paper arguments.

The [controls](../enhancement-controls-report.txt) include two-term Koszul complexes over truncated polynomial rings, rational matrix corners, simultaneous conjugation and rational weights. In particular the negative tests include maps which vanish on cohomology without being null-homotopic and a triangular module for which the simple quotient argument would fail.
