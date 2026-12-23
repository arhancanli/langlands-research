# A mixed moment in rank six

[Manuscript](mixedmean.pdf) · [Source](mixedmean.tex) · [Lean theorem list](../mixedmean.roots) · [Finite controls](../check_mixedmean.py)

This draft proposes an all-coefficient irreducibility criterion for regular algebraic cuspidal GL(6) without a Hecke twist relating the cusp to its ordinary contragredient. A reducible member would need a four-dimensional piece with a symmetric list somewhere and a list failing the block test somewhere. The two places may differ. The criterion leaves cases open, including a four with jumps 0, 1, 3, 4.

Over a totally real field, Corollary 3 applies to six jumps 0, 1, 2, B, B+1, B+2 up to translation for B at least five at every embedding. Only three symmetric quartets need to be checked at each embedding. The argument also proposes mixed orthogonality for a plane and a larger system of any rank at least three under the hypotheses of Theorem 4.

## Points for review

1. In §2 check the use of [Irreducibility tests in rank six](sixfold.pdf) and the passage to a quadratic CM field. Verify that cyclic decomposition groups give common plane polynomials even at places with repeated roots. Part (1) of Theorem 1 separately uses [Exterior cubes after potential automorphy](polebound.pdf).
2. In §3 check the two different uses of the fields of realization of the plane. Its second moment comes from signed Brauer induction. For an upper bound on its fourth moment, the degree-one places over the cyclic fixed fields suffice with [Gelbart and Jacquet](https://archive.numdam.org/articles/10.24033/asens.1355/). Prime powers remain in all trace means. Pairwise disjointness alone would not justify the fourth moment calculation for the field tests.
3. In §§4–5 check the rank-four induction, residual irreducibility after the two cyclotomic choices, the split prime test across all places and the product of two marked varieties. The degree bounds come from [Frobenius moments from automorphic tensor products](sieve.pdf). Check the local components against [Dieulefait and Freitas, Theorem 1.2](https://hexagonmath.org/pdf/2612.04350v1) and [the earlier single transfer](wedge.pdf).
4. In §§6–7 check [Matsumoto, Proposition 5.17 and Theorems 4.56 and 4.52](https://arxiv.org/abs/2312.01551v3). The same rank-64 lift must work in both final transfers for the rank-six application. Check the extra quadratic separation of the induced system, independence at the new unipotent place and the use of [Patrikis and Taylor, Theorem 2.1](https://arxiv.org/abs/1307.1640) for products of two auxiliary factors.

## Reproduction

Run `./check_mixedmean.sh` and `python3 -I check_mixedmean.py` from the repository root. Compare the [standalone replay](../mixedmean-report.txt), [full replay](../lean-report.txt) and [control output](../mixedmean-controls-report.txt).

[MixedExclusion.lean](../MixedExclusion.lean) combines the analytic estimates under explicit hypotheses. [MixedMonodromy.lean](../MixedMonodromy.lean) proves the two matrix permutations for equal dimensions. [MixedRectangle.lean](../MixedRectangle.lean) proves the sequence classification with no parity restriction. The global Galois, analytic and automorphic inputs remain outside these Lean proofs.
