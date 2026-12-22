# Prescribing cuspidal multiplicities for special linear groups

[Paper, 14 pages](multiplicities.pdf) · [TeX](multiplicities.tex) · [Formal statements](../multiplicities.roots) · [Finite checks](../multiplicities-controls-report.txt)

## Proposed results

[Theorem 1](multiplicities.pdf#page=1) fixes **any** global field, including number fields and characteristic two. For each $n=2^k$ with $k\ge2$ it proposes every exact cuspidal multiplicity from $1$ to $n$ for globally generic tempered representations of $\mathrm{SL}_n$. One choice of almost all local components works for the entire interval up to $n/2$. Another works for all odd counts below $n$.

[Theorem 2](multiplicities.pdf#page=2) classifies the general linear cusps with the maximum $n^2$ self twists. The strong classes in a weak class are indexed by perfect pairings on one abelian Galois quotient. A single multiplicity counts only the pairings with specified restrictions to all decomposition groups. [Corollary 7](multiplicities.pdf#page=6) gives transfers at all places for algebraic representations on products in this case.

[Theorem 11](multiplicities.pdf#page=9) gives an inversion formula to separate copies using rational Whittaker coefficients. [Theorem 12](multiplicities.pdf#page=10) describes which systems of local restrictions can arise over a fixed field. [Page 13](multiplicities.pdf#page=13) gives the sharp upper bound for a simultaneous family with both parities in the elementary abelian case, and a four-row example for multiplicity three.

## Review the argument

1. [Lemmas 3 and 4](multiplicities.pdf#page=3) use the actual Galois group, with no identification by its outer automorphisms. Check the norm sequence using [Tate, Section 1](https://www.math.ias.edu/~goresky/pdf/3-01Tate.pdf#page=8) and the discrete Galois vanishing recalled by [Rajan](https://arxiv.org/abs/math/0209219).
2. [Proposition 5 and Lemma 6](multiplicities.pdf#page=4) use [Arthur and Clozel, Chapter III](https://www.claymath.org/library/cw/arthur/pdf/30.pdf#page=218). Verify the equality case of the base change norm identity and the scalar restriction at the bad places, with [local base change](https://webusers.imj-prg.fr/~michael.harris/SatoTate/notes/GL%28n%29.pdf#page=3). The function field argument uses [Laurent Lafforgue](https://www.laurentlafforgue.org/math/fulltext.pdf).
3. [The passage to copies](multiplicities.pdf#page=6) uses Hiraga and Saito for number fields as discussed in [Anandavardhanan and Matringe, Section 9](https://msp.org/ant/2023/17-1/ant-v17-n1-p02-s.pdf#page=30). The function field proof uses the cuspidal subspace only. Check the compact determinant projection when the characteristic divides $n$. See also [Labesse and Schwermer](https://arxiv.org/abs/1812.03033) and [Lapid's weak count](https://ems.press/content/serial-article-files/25824?nt=1#page=9).
4. [Lemma 10](multiplicities.pdf#page=8) pairs the characters of the Hasse norm obstruction with differences of pairings trivial on all decomposition groups. Inspect the normalization of the twisting operator in Theorem 11 and the use of variable test vectors in inversion.
5. [Lemma 13](multiplicities.pdf#page=10) uses two fresh primes with the same evaluation on a finite group of principal elements. In the realization argument the old inertia generators ensure disjointness from the cyclotomic extension used to choose the next primes.

## Reproduce the finite proofs

After the [repository setup](../README.md#reproduce-the-proofs), run

~~~sh
./check_multiplicities.sh
python3 -I check_multiplicities.py
~~~

[MultiArrow](../MultiArrow.lean) derives the determinant recursion over arbitrary commutative rings. [MultiCount](../MultiCount.lean), [MultiBoxes](../MultiBoxes.lean) and [MultiAll](../MultiAll.lean) give the exact intervals with independent free entries. [MultiAlt](../MultiAlt.lean) proves the equivalence with alternating matrices subject to individual coordinate tests. [MultiParity](../MultiParity.lean) pairs inverse permutations and uses a collision on the paired entries. [MultiSharp](../MultiSharp.lean) proves the parity obstruction and the combined prescription theorems. The [kernel replay](../multiplicities-report.txt) covers 57 statements.

[Independent controls](../check_multiplicities.py) enumerate every binary alternating matrix and every coordinate mask through dimension six, including 14,348,907 partial assignments there. They also test a separate prescription algorithm, cyclic shift and diagonal matrices at composite orders, and the Fourier inverse.

The paper is a proof draft for independent review. The formal checks concern the finite counts and their bounds. The class field theory, automorphic arguments and period comparison remain written proofs. No priority claim is made.
