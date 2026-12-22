# Global Arthur parameters at ramified places

[Read the proof draft](simultaneous.pdf) · [TeX](simultaneous.tex) · [Lean statements](../simultaneous.roots) · [Replay report](../simultaneous-report.txt)

## What is at stake

Suppose two automorphic representations give the same spherical eigenvalues away from a finite set. Those eigenvalues can miss the distinction between the two representations. Can we choose a global parameter carrying an Arthur triple that recovers the right representation at every ramified place as well?

[Theorem 1](simultaneous.pdf#page=2) proposes an affirmative answer for the **entire Hilbert support of every split connected reductive group over a global function field**. It requires that the representation's simple Hecke module occur in the compact specialization for the chosen excursion character. It includes residual representations and exceptional points in continuous families. [Corollary 13](simultaneous.pdf#page=15) removes the central lattice by twisting. The compact specialization is made after normalization.

[Theorem 15](simultaneous.pdf#page=17) bounds the local monodromy orbit, with equality for tempered local representations. [Theorem 17](simultaneous.pdf#page=18) proposes transfer to every general linear group with the prescribed semisimple local parameter at every place. Its uniqueness concerns the linear target in the Hilbert support. The existence argument extends to arbitrary split type A targets.

These are proposed proofs for independent review. The argument relies on recent geometric manuscripts and the companion [spherical enhancement](enhancement.pdf) and [type A](typea.pdf) arguments. It assumes no conjectural local packet formula. It leaves open the general reverse direction, the selection of monodromy at non-tempered places and general multiplicity and endoscopic formulas.

## How to test the proof

1. [The ideal argument](simultaneous.pdf#page=4) passes from a statement about operators on a closed summand to one particular simple module in a finite specialization. Check the minimal stable submodule in Lemma 5. A common eigenvector need not exist.
2. [Lemma 6](simultaneous.pdf#page=6) compares neutral excursions after restriction to the derived group. Check that the projected torus bundle is constant through the whole modification and that the chosen fibre retains the correct level and partial Frobenius actions.
3. [Proposition 8](simultaneous.pdf#page=8) finds one point detecting arbitrarily late vectors at every finite auxiliary level. The detecting simple quotients may vary. A nonnormal operator can defeat the argument in Lemma 7.
4. [Lemmas 9 and 10](simultaneous.pdf#page=10) put the whole sequence into the cyclic module. Check the use of the adjoint tuple functions, the restriction on the shifted sequence and the extension of a character by integrality.
5. [Lemma 11](simultaneous.pdf#page=13) and [Proposition 12](simultaneous.pdf#page=14) are the main geometric checks. Compare the [local models and connectivity](enhancement.pdf#page=7) and the [cited geometric manuscript](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Global-Arthur-Enhancements-of-Cuspidal-Excursion-Parameters-October-5-2026/manuscript.pdf). The proof needs the whole sequence for relations, the zeroth coordinate for comparison and a common denominator before mapping into cohomology. It does not require a shift operator on the geometric target.
6. For the [ramified identification](simultaneous.pdf#page=5), compare [Li-Huerta, Theorems 6.12 and 6.15](https://math.mit.edu/~sdlh/papers/gl_fs.pdf#page=49). The distinction between the full compact and cuspidal statements matters.
7. [Page 18](simultaneous.pdf#page=18) separates the global localization from the diagonal bound. A pair of dimensions 2 and 3 gives partitions (2,2,2) and (4,2). At a tempered place the proof predicts the second partition for the local lift.

## Reproduction

Run `./check_simultaneous.sh` after the repository setup and `python3 -I check_simultaneous.py` for the finite tests.

| Part | Checked files |
|---|---|
| Tail detection and exceptional null sets | [SATail](../SATail.lean), [SAMass](../SAMass.lean) |
| Shift and finite recurrence | [SAShift](../SAShift.lean) |
| Clearing a denominator and testing a tail | [SAClear](../SAClear.lean), [SATests](../SATests.lean) |
| Selecting a character | [SASelect](../SASelect.lean), [SAEigen](../SAEigen.lean), [SACharacter](../SACharacter.lean) |
| Specialization and ideal obstruction | [SAReturn](../SAReturn.lean), [SASpectrum](../SASpectrum.lean), [SAIdeal](../SAIdeal.lean) |

The 42 selected statements concern the indicated arguments with their hypotheses. They do not formalize the full proof or the geometric inputs. The [exact finite controls](../check_simultaneous.py) and [output](../simultaneous-controls-report.txt) include a triangular algebra with no required simultaneous eigenvector, a nonnormal counterexample to an unrestricted tail lemma, rank calculations by integer elimination and recovery of shifted block lists.
