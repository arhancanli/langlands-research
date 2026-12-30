# Solvable transfer with repeated weights

[Manuscript](orbitclass.pdf) · [TeX](orbitclass.tex) · [Lean statements](../orbitclass.roots) · [Finite checks](../check_orbitclass.py)

Research draft for independent review, December 30, 2026.

## The proposed result

Let $L/F$ be solvable Galois, with both fields totally real or CM. Start from a regular algebraic cusp over $L$, up to normalization. Theorem 1 treats its full fibre over every intermediate field when the following conditions hold.

* Distinct translates have disjoint infinity exponents at every embedding. A single translate may occur many times in a change to $L$.
* The attached representation of the top cusp is irreducible at one coefficient prime.
* Its stabilizer is cyclic, abelian with the specified extension, or embedded in a nilpotent quotient of a subnormal overgroup.

The draft proposes strong base change and induction between all intermediate fields in this fibre, including singular cusps, and tensor products with every representation of the corresponding finite quotient. It computes multiplicities from projective representations of the stabilizers. Section 3 gives a more general integral criterion, and Section 6 discusses Galois representations and descent of monodromy.

## The first nonmonomial example

Section 7 starts with an algebraic Hecke character. A binary tetrahedral factor supplies a nonmonomial two-dimensional representation. Its restriction to a diagonal quaternion subgroup is irreducible. The smallest instance in this family gives a regular cusp of rank 600 with a proposed cuspidal tensor lift of rank 1,200. Each infinity exponent is repeated twice. The finite check also tests a sum of two regular constituents with the same infinity multiplicities and different character values.

## Review priorities

| Step | What to verify |
|---|---|
| Section 2 | A common arithmetic shift is retained when ranks change. Cyclic descent uses the attachment only after regularity has been checked. |
| Section 3 | In the Mackey formula both intersection subgroups are subnormal in their respective groups. Pairing the regular lists computes the Gram matrix. Integrality and positive rank force a norm-one virtual image to be a positive cusp. |
| Section 4 | The semisimple comparison at a fresh coefficient prime recovers automorphic blocks at every finite place. Complex conjugation and determinants recover the real signs for repeated exponents. |
| Section 5 | The scalar multiplier on the isotypic factor cancels on the inducing line. The intersection with the stabilizer must equal the line subgroup exactly. |
| Section 6 | The single-generator presentation gives genuine semisimple attachments at every coefficient prime. Descent of full monodromy requires equality of the rank sums over the top field. |
| Section 7 | The character has the required stabilizer, which is a retract and fails subnormality. The last quadratic induction has a repeated infinity list. |

## Inputs and scope

The main argument uses prime cyclic transfer, class field theory, the regular algebraic Galois attachment, [Varma's semisimple comparison](https://doi.org/10.1017/fms.2024.7) and [Caraiani and Le Hung on complex conjugation](https://arxiv.org/abs/1409.2158). The comparison at the coefficient characteristic uses [A'Campo, Hevesi, Thorne and Whitmore](https://arxiv.org/abs/2607.11763).

For an algebraic Hecke character the initial irreducibility is automatic. For arbitrary rank, invoking [Barez, Theorem A](https://hexagonmath.org/pdf/2612.09242v1) would supply the one-prime condition. Section 2 separately records the implication of that preprint for [Goel, Theorems B and C](https://hexagonmath.org/pdf/2612.02004v1). Those two general transfer statements retain regularity of the respective lists. We have not independently checked the all-rank irreducibility proof.

No general theorem for arbitrary solvable transfer, arbitrary finite-image tensor products outside these fibres, or all Artin representations is claimed.

## Reproduction

Run `./check_orbitclass.sh` in the repository's Lean environment and `python3 -I check_orbitclass.py`. Compare the [standalone kernel report](../orbitclass-report.txt) and the [finite report](../orbitclass-controls-report.txt).

The 59 selected Lean statements include an induction-in-stages equivalence, Frobenius reciprocity, the subgroup and list arguments, cocycle normalization, the signed norm calculation, and three local recovery calculations. The finite script checks the group of order 4,800, the projective obstruction on a Klein four group, sign multiplicities and 35,959 interval configurations. The correspondence in automorphic representation theory remains a written argument.
