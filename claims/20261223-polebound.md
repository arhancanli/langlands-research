# Exterior cubes after potential automorphy

[Draft PDF](polebound.pdf) · [TeX](polebound.tex) · [47 Lean statements](../polebound.roots) · [Finite controls](../check_polebound.py)

This is a proposed proof with two separate claims. Both require independent mathematical review.

**Analytic claim.** Take a strongly irreducible regular six-dimensional Galois representation with a cuspidal realization over a Galois extension as in Theorem 1. The draft proposes that every unitary twist of its partial exterior cube is holomorphic at one on the original field. A zero would have to be simple and the determinant times the square of the twist would have to be trivial. [Yamana](https://doi.org/10.1007/s00209-014-1366-7) studied the classification of poles when a cusp is given. Here only the extension carries a cusp.

**Application.** For a rank-six regular algebraic cusp without an ordinary multiplier over a totally real or CM field, reducibility would force a plane and a four at every coefficient prime, with the same labelled weights. At some embedding the outer gaps of the four would have to be equal. Thus one can exclude reducibility if every possible four at every embedding has unequal outer gaps. A repeated pair sum at just one embedding can prevent the argument.

## Review in order

1. In §2 compare the upper bound of [Ginzburg and Rallis](https://doi.org/10.1023/A:1002461508749) with the product nonvanishing input of [Shahidi](https://www.math.purdue.edu/~fshahidi/articles/Shahidi%20%5B1990%2C%2023pp%5D---Automorphic%20L-functions%2C%20a%20survey.pdf). Check the Levi, twist convention, common omitted places and the possible pole of the second factor.
2. In §3 check realization over each cyclic fixed field, including fields of mixed signature. The first descent uses [ACC, Proposition 6.5.13(2)](https://arxiv.org/abs/1812.09999v2) over totally real or CM fields. The next step uses ordinary cyclic base change. Check the equality for the sum over the fixed twists using the subgroup of squares.
3. In §4 the complex coefficients act on logarithmic derivatives. Orthogonality contributes exactly the factor that cancels the denominator of induction. The identity element gives the strict inequality. Verify integrality separately by Brauer induction.
4. The application in §§5–6 depends on [the earlier rank-six draft](sixfold.pdf) and [the potential automorphy argument in §3 of the rank-five draft](wedge.pdf). Check the plane realization, the passage from a density-one polynomial comparison to labelled jumps on the extension, and regularity of the exterior square. The cancellation of the mixed terms gives the two orders without assuming their separate analytic continuation.

## Reproduce the local checks

Run `./check_polebound.sh` and `python3 -I check_polebound.py` in the repository root. Compare the [standalone replay](../polebound-report.txt), [repository replay](../lean-report.txt) and [control output](../polebound-controls-report.txt). The Lean checks include the finite induction formula, the order inequalities conditional on the analytic inputs, and the identities for four roots. The global automorphy and analytic results have not been formalized.
