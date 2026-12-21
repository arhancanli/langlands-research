# Quaternion systems in genus two

[Manuscript](quaternion.pdf) · [Source](quaternion.tex) · [Lean roots](../quaternion.roots) · [Replay](../quaternion-report.txt)

**Proposed result on 21 December 2026.** For curves branched at six prime-field points over a square field, the count covers all determinant-one rank-two systems of geometric image $Q_8$. Each curve has 60 geometric classes and two arithmetic signs per class. The four specific curves give the following numbers.

| Field size | Systems with central order four | Systems with central order one, two or three | Remaining systems in the family |
|---:|---:|---:|---:|
| 49 | 7 | 0 | 113 |
| 169 | 20 | 0 | 100 |
| 289 | 26 | 0 | 94 |
| 1681 | 28 | 0 | 92 |

These counts persist over all finite constant extensions. The proof uses a quadratic norm description of covers, the central extension cocycle, Poincaré duality and exact trace computations. Independent review is pending. Only the conclusion about split $\mathrm{SO}_5$ in the last section needs [the spherical occurrence criterion](20261221-occurs.md). Other monodromy groups may add to that dimension.

## Reproduce and challenge the calculation

* `python3 -I check_quaternion.py` uses NumPy in the environment described in the [README](../README.md). It computes first and second Frobenius traces. The [output](../quaternion-controls-report.txt) specifies each multiplicity and the two traces. A slower scalar calculation checks the second traces at 7 and 13.
* `python3 -I check_quaternion_direct.py` uses only the standard library. The [second program](../check_quaternion_direct.py) constructs norm polynomials by interpolation, counts rational points on the two normalized covers and reports [all first-trace distributions](../quaternion_direct-controls-report.txt). Its local expansions test the first nonzero term of each vanishing radicand and reject insufficient precision.
* `./check_quaternion.sh` replays 18 declarations, with 16,598 in their dependency closure. `QuaternionLift.lean` checks the algebra of the double cover and lifts. `QuaternionIntegral.lean` proves the torsion exclusion over any characteristic-zero field. `QuaternionTable.lean` proves persistence of the normalized spectrum tests from the 16 tabulated rows and checks the totals. The input table itself comes from the programs.

The highest-priority mathematical checks are the exhaustiveness of the fifteen projective planes, the four geometric twist classes, and the local unit at branch points and infinity. Neither program uses a numerical tolerance. The Lean declarations do not include the point counts or the cohomological comparison.
