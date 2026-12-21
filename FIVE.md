# Icosahedral consequences to check

Draft, 20 December 2026. Everything depending on ANGULAR.md remains a conditional candidate. This note concerns **ordinary** representations of A₅ and S₅. Prior work already gives the representation-theoretic steps below. The target here is to supply a binary match in the case of an imaginary quadratic sign field.

## A₅ over an imaginary quadratic field E

Suppose every irreducible two-dimensional finite-image complex Galois representation over E has a cuspidal match at all places. For an A₅ extension, the two inequivalent embeddings A₅ → PGL₂(ℂ) give projective Galois representations with finite image. Tate's projective lifting theorem gives linear lifts. Concretely the obstruction from the binary group takes values in order two scalars. Its image in H²(G_E,ℚ/ℤ) vanishes, and a continuous correcting cochain to the discrete torsion group has finite image by compactness. See [Calegari and Mazur, §5.2](https://math.uchicago.edu/~fcale/papers/calmazur2.pdf) and [Calegari, Lemma 3.1](https://math.uchicago.edu/~fcale/papers/S5.pdf).

Let τ be one lift and τ′ a conjugate taking √5 to −√5. A scalar correction by a character can be used if needed. The adjoints give the two threes. The tensor of the two lifts is projectively the ordinary four. Indeed on the binary group the tensor of the two faithful planes has central sign +1 and the deleted permutation character. Two linear maps with the same projectivization after conjugation differ by a character, so correct the tensor by that character. The five is Sym⁴(τ) det(τ)⁻². The usual adjoint, GL₂ × GL₂ tensor and symmetric fourth transfers supply the corresponding weak matches. The transfers are cuspidal by the icosahedral criteria, or by the simple Rankin–Selberg pole for an irreducible finite parameter once unitarity of the isobaric summands is justified. See [Goel, §4](https://hexagonmath.org/pdf/2612.02011v1) for related constructions.

## S₅ over the rationals with odd complex conjugation

Let L/ℚ have group S₅ and E be the fixed field of A₅. A transposition as complex conjugation makes E imaginary quadratic. The only other odd cycle possibilities have orders four and six, so a negative discriminant for the quintic field gives precisely this case. Assume the preceding binary matches, and assume also the real nonvanishing condition for the Artin denominator below. The latter is supplied, conditionally here, by [Liu, Theorem 1.1](https://arxiv.org/abs/2612.28560). Liu's Theorem 14.1 is an additional analytic comparison input.

* The six is quadratic induction of one of the threes over E. The two threes are exchanged, so induction is cuspidal.
* For the four use the Asai transfer of τ from E. Restriction of its Galois tensor induction to G_E is τ ⊗ τᶜ. Its projectivization agrees there with the standard four V. Agreement in PGL₄ on G_E extends to G_ℚ since the projective centralizer is trivial. Indeed any centralizing matrix defines a self twist of V on A₅, hence a trivial character by perfectness and then a scalar by Schur's lemma. The two linear representations therefore differ by a global finite-order character. Twisting the Asai transfer corrects it. The two adjoints are distinct, which gives the cuspidality criterion. This is the mechanism of [Calegari, §3](https://math.uchicago.edu/~fcale/papers/S5.pdf). His specific modularity hypotheses are separate from the present input.
* Put W = Sym² V − 1 − V. Its restriction to A₅ is the five and its determinant is trivial. Its cuspidal match over E is invariant by strong multiplicity one, so cyclic descent gives a cusp Π over ℚ. The two choices differ by the quadratic sign character ε. Choose determinant one, possible and unique by odd degree and base change of the central character. Then Π is self-dual by that uniqueness. This determines the spectrum on even classes. On odd classes it gives unitary roots, inverse symmetry and the square spectrum.

For an odd g at a good prime, write r = tr W(g), a = tr Π. The last column compares End(Π ⊕ Π ⊕ ε) and End(W ⊕ W ⊕ ε).

| g | eigenvalues of W(g)² | r | possible a | (2a−1)²−(2r−1)² |
|---|---|---:|---|---|
| (12) | 1 five times | 1 | 5, 1, −3 | 80, 0, 48 |
| (1234) | 1 three times and −1 twice | −1 | 3, −1 | 16, 0 |
| (12)(345) | 1, ω, ω, ω², ω² | 1 | 3, 1, −1 | 24, 0, 8 |

Here ω is a primitive cube root. Equality singles out the correct spectrum in each row. This comparison is **exactly four times [Goel's test in §8.3](https://hexagonmath.org/pdf/2612.02011v1#page=27)**. No priority claimed. For (12) count negative signs in pairs. For (1234) one i and one −i leave three signs with even negative count. In the last row one real root must be +1 and each remaining conjugate pair has trace +1 or −1. These descriptions also give uniqueness.

Apply Liu's comparison to the completed quotient corresponding to the last column. In the numerator use Rankin–Selberg for the unitary isobaric sum 2Π ⊞ ε against its contragredient. In the denominator use the Artin function of End(2W ⊕ ε). The pole orders at one are both five by multiplicity and irreducibility. No other real pole above one half occurs under the stated nonvanishing assumption. The gamma and bad Euler contributions meet the inverse holomorphy condition because Artin factors have no poles there, and local automorphic factors have entire reciprocals. At good primes all powers have bounded traces. The last column is nonnegative, and even elements give zero. In fact this also holds at higher powers because even powers match and every odd power is again covered by the table. Theorem 14.1 forces the good-prime differences to vanish. The table then gives the weak match for W, and twisting gives Wε. Together with the two characters and the preceding constructions this accounts for dimensions 1,1,4,4,5,5,6.

The preceding construction gives agreement at almost all places. The [recovery argument](claims/20261221-recovery.md) now supplies the local step. For these particular base fields [Goel's Theorem D](https://hexagonmath.org/pdf/2612.02004v1#page=22) also applies directly. The binary match and the analytic comparison remain separate inputs. The argument makes no automatic assertion for a totally real sign field with trivial complex conjugation. The 2026 Goel paper already treats double-transposition conjugations with stated auxiliary hypotheses.

For a direct finite check run `python3 -I check_s5.py`. It builds W independently from the six Sylow 5-subgroups. The character comparison with Sym² V − 1 − V, trivial determinant and irreducibility on both groups are tested on all 120 elements. At the 60 odd elements the code enumerates every reciprocal determinant-one multiset of five twelfth roots with the required square. Their powers, traces in ℤ[ζ₁₂] and equality criteria are checked for a full period. See s5-report.txt. This calculation is finite-group evidence only.

## Follow-up, 21 December

[Five-letter Artin parameters](claims/20261221-five.md) also treats both projective lists and the remaining sign obstruction. The ordinary comparison above is used at one only, and the real zero condition can be weakened as described in that manuscript.

As of 21 December, [Goel, Theorem 4.3](https://hexagonmath.org/pdf/2612.05101v1#page=15) reports the binary input over an imaginary quadratic sign field. Treat this as external work under review. See GLOBAL.md for its scope. Neither this nor the zero locations alone identify both spin signs.
