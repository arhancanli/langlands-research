# Companions by descent from potential automorphy

[Manuscript](companions.pdf) · [TeX](companions.tex) · [Lean statements](../companions.roots) · [Kernel replay](../companions-report.txt) · [Control results](../companions-controls-report.txt)

## What the draft claims

One Galois representation over a totally real or CM field determines a regular weakly compatible system if its restriction to one Galois extension of such fields is irreducible and comes from a regular algebraic cusp. The new members can split. Section 2 identifies their constituents by the orbits on the irreducible pieces after restriction. The argument allows the auxiliary field to change the group of connected components.

The second theorem supplies a common extension for a list of ordinary representations, possibly at different primes. It requires finite ramification, $p>n$, absence of a primitive $p$th root of unity from the field, residual decomposed genericity and irreducibility with adequate image on the cyclotomic kernel. The final theorem uses such a common extension to obtain a functional equation and a Galois formula for the pole at one of twisted products. The twisting representation must factor through the Galois group of the common extension.

This is an AI-assisted proof proposal using the cited literature, including preprints. The ordinary proof does not use the [change of weight draft](20261231-switch.md) or the [regular systems draft](20261231-systems.md). There is no claim of automorphy over the original field, irreducibility of every companion or general equality of monodromy at exceptional coefficient primes. The analytic continuation is meromorphic.

## Review priorities

1. Compare the construction with [Barnet-Lamb, Gee, Geraghty and Taylor, Theorem 5.5.1](https://arxiv.org/abs/1010.2561v4). In Section 2 verify that the subgroup acts on the projectors without extra scalar factors. Check the signed norm inequality even for terms cancelling completely on restriction.
2. Check solvable descent against [Allen et al., Proposition 6.5.13](https://arxiv.org/abs/1812.09999v2). The local decomposition group is solvable even for a wildly ramified place. Check the use of [A’Campo et al.](https://arxiv.org/abs/2607.11763v1) for comparisons at the coefficient characteristic.
3. In Section 4 distinguish the generic parameter chosen from an automorphic representation from the Weil–Deligne parameter of an individual companion. Follow the argument with linked intervals and the sign at a real place.
4. In Section 5 check the two markings in [Qian](https://doi.org/10.1007/s00222-022-01161-6), the negative valuation at each original prime, the positive valuation at the common switching prime and both uses of [Matsumoto, Theorem 4.56](https://arxiv.org/abs/2312.01551v3).
5. For the pole formula verify the sign of the cyclotomic power and the use of the larger member’s initial prime. The group-invariant formula is asserted at specified coefficient places. A single prime of simultaneous irreducibility is unnecessary.

## Reproduction

Run `./check_companions.sh` and `python3 -I check_companions.py` from the repository root. The 27 Lean statements cover algebraic and combinatorial steps. The tests enumerate signed representations of the symmetric group on four letters and multisets of segments. The global arithmetic and analytic theorems require separate review.
