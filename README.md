# Langlands research

Research drafts, Lean 4 proofs and reproducible calculations on local converse theorems, global reciprocity and automorphic $L$-functions.

**Status** — These are AI-assisted working papers for independent review. The Langlands programme remains open. A successful Lean run establishes the statements in the selected declarations under their actual hypotheses. The manuscripts include additional arguments and external inputs. Each review guide identifies steps that still need checking.

## Main results under review

[Tensor contacts and automorphy lifting at every prime](claims/20270101-coprime.md) gives an exact rule for tensor contact ranks and proposes automorphy lifting for regular potentially crystalline polarized representations over CM and totally real fields. The argument requires an automorphic witness for the residual pair and explicit image conditions. A separate result proposes existence of lifts on prescribed potentially semistable components with at most one further place.

[Changing weights and lifting on prescribed components](claims/20270101-paired.md) proposes a simultaneous change of regular weights and tame components, and a separate finiteness and automorphy theorem on the components through an automorphic witness. The proofs start from a known automorphic lift and include explicit field and image conditions at every prime. The change of weight leaves the components above the coefficient prime unspecified.

**Correction at 2.** The [second revision of the invariant norm paper](claims/20270101-fold.md) corrects an undercount of the scalar classes at the original field. Section 10 proposes an extra determinant equation at a separate place over 2. The [new Lean proofs](dyadic.roots) cover the character count in the finite model and the elimination of the variable over a complete local ring. The global argument still needs review.

[Trace characters and simultaneous specialization](claims/20270101-slot.md) gives a two-way test for occurrence in parabolic induction and a criterion for prescribing several tame components through augmentation. It identifies the joint dimension bound needed for the comparison. The [follow-up](claims/20270101-paired.md) proposes the arithmetic construction with an automorphic witness.

[Prescribed semistable components and invariant norms at every prime](claims/20270101-fold.md) proposes a globalization of individual components and an admissible unitary embedding in the generic Breuil–Schneider problem. It gives a shorter argument for odd primes prime to the rank. The all-prime proof uses Gu’s preprint and the reciprocity statement attributed there to an external Lean library. Reducible standard modules remain separate.

[Integral Hecke operators on the Hodge polygon domain](claims/20270101-polygon.md) proposes a finite Hecke criterion and a proof of the integral closure prediction in Remark 4.21 of Caraiani et al. It treats arbitrary supercuspidal supports and the finite algebra question for the potentially semistable centre in Hevesi’s Remark 5.6. The bounds in the interior are at fixed level.

[Companions by descent from potential automorphy](claims/20270101-companions.md) proposes descent of a compatible system from a single irreducible cuspidal restriction. It gives an ordinary application at different input primes, canonical generic local parameters and a twisted pole formula. The ordinary argument uses the cited literature independently of the change of weight draft.

[Potential automorphy of regular compatible systems](claims/20261231-systems.md) deduces simultaneous potential automorphy over totally real and CM fields from the proposed change of weight theorem and cited inputs. The consequences include density-one irreducibility and full local compatibility for regular algebraic cusps, and a density-one weight–monodromy assertion for pure regular geometric systems.

[Automorphy lifting by change of weight over CM fields](claims/20261231-switch.md) proposes nonpolarized lifting for regular potentially crystalline representations in rank $n$ for $p>2n$, and potential automorphy under residual hypotheses. The lifting argument uses an automorphic witness with zero monodromy at $p$, a common Hecke algebra for three complexes and a quadratic induction. It depends on both local companion drafts and recent preprints.

[Common components of crystalline Frobenius graphs](claims/20261230-junction.md) proposes a common component with independent normalized Frobenius coordinates after local extension, for odd primes and regular types. For prescribed representations the criterion is equality of Newton–Hodge contact ranks, using recent work of Dieulefait and Freitas. The stack argument uses Wang’s interpolation theorem.

[Spherical comparison for algebraic weights](claims/20261230-weights.md) proposes two explicit maps between full algebraic reductions with a common residual lowest character. The return maps are the same polynomial in the normalized Hecke operators. A separate parity criterion detects when a characteristic-zero component survives. No global automorphy lifting conclusion is claimed.

[Solvable transfer with repeated weights](claims/20261230-orbitclass.md) proposes base change, induction and all finite quotient twists within specified cuspidal fibres of solvable extensions of totally real or CM fields. A nonmonomial twist in the first example doubles rank 600 to 1,200 with each weight repeated. The argument requires separation of distinct translates, one-prime irreducibility at the top and a stabilizer condition. It includes an independent comparison of monodromy ranks.

[Base change and induction in every rank for cubic extensions](claims/20261223-triad.md) proposes strong base change and strong automorphic induction for arbitrary cubic number-field extensions in every rank, with no algebraicity condition. It gives all cuspidal fibres in the nonnormal case. The argument depends on the recent half-rank converse theorem.

[Inseparability of the principal coadjoint flag](claims/20261223-pinning.md) proposes a calculation of the principal flag stabilizer for smooth centre in every characteristic. It gives a finite jet criterion, the exact dimension difference on the canonical family, and a test function for all types. A Hecke support estimate remains open.

[Strong induction through rank six](claims/20261223-twists.md) proposes strong automorphic induction under joint regularity through input rank six for every intermediate field of a solvable Galois extension of totally real or CM fields. It removes the group and coefficient restrictions in the previous rank-six draft. A second theorem reduces the general cuspidal-top case over imaginary CM fields to separating twists.

[Solvable induction in rank six](claims/20261223-angles.md) proposes strong automorphic induction under joint regularity through input rank five and four families in rank six, including abelian translations with nilpotent stabilizer. The argument detects relative twists by conditional second moments.

[A mixed moment in rank six](claims/20261223-mixedmean.md) proposes mixed orthogonality for a plane and a larger system satisfying a block condition. In rank six without an ordinary multiplier it gives a second obstruction to a plane and a four. The totally real examples include jumps 0, 1, 2, B, B+1, B+2 for B at least five.

[Exterior cubes after potential automorphy](claims/20261223-polebound.md) proposes holomorphy at one for twisted exterior cubes after potential automorphy. Its application would force a four-dimensional summand of a reducible rank-six cusp without a multiplier to have equal outer gaps at some embedding.

[Irreducibility tests in rank six](claims/20261223-sixfold.md) proposes to exclude two triples at every prime and three planes without an ordinary multiplier, to prove natural density-one irreducibility with an ordinary multiplier, and to propagate a reciprocal tensor action at every prime.

[Solvable base change through rank six](claims/20261223-every.md) proposes strong isobaric base change through rank six for every intermediate field of a solvable Galois extension of totally real or CM fields. The rank-six argument drops the two weight tests in the earlier draft. It uses a new pole-order contradiction and separate potential automorphy inputs. The global proof awaits independent review.

[Solvable base change in rank six](claims/20261223-sextic.md) proposes strong base change to all intermediate fields under two weight tests. The proof compares cyclic descents by exterior powers and a test on the terms of degree zero. The general balanced case remains open.

[Adelic maximality for cohomology and polarizable automorphic systems](claims/20261223-adelic.md) derives Larsen’s local maximality and Hui–Larsen’s adelic conclusions from a recent integral comparison for cohomology. It also proposes an exact joint commutator image for arbitrary ranks of polarizable regular algebraic cusps over the connectedness field. Both deductions need independent review.

[Irreducibility at every prime for polarizable regular algebraic cuspidal representations](claims/20261223-polar.md) proposes all-prime characteristic-zero irreducibility in every rank for polarizable regular algebraic cusps over totally real and CM fields. The residual argument covers all sufficiently large primes over a family of solvable extensions. Both deductions rely on recent comparison results identified in the guide.

[Irreducibility outside finitely many primes](claims/20261223-cofinite.md) proposes characteristic-zero irreducibility for all sufficiently large coefficient primes in rank four and in ordinarily essentially self-dual rank five over totally real and CM fields. It tests a single four-dimensional constituent at the prime where the split occurs. The exceptional set remains uncontrolled.

[The exterior-square test in rank five](claims/20261223-wedge.md) proposes two exclusions for a line in rank five. One uses a pole of the exterior square. The other uses first moments and a block test. Lean proves the exact test for symmetric quartets. Consecutive centered fives remain outside both arguments.

[Symmetric powers in rank three](claims/20261223-triangle.md) proposes tensor transfers for products of symmetric powers over imaginary CM fields with an interval tiling at each embedding, uniformly over Galois extensions after one odd-degree step. The paper also proposes a positive-density monodromy comparison and exponent bounds, including 5/22 in the eligible ternary square case. Lean verifies the exact test on ternary weights. The global results remain under review.

[Galois base change in rank three](claims/20261223-tower.md) proposes full local transfers of ternary cusps and specified binary symmetric powers over imaginary CM fields after a single odd-degree step. The later extension can be any Galois CM extension of the enlarged base, with arbitrary ramification. The initial step remains in the statement.

[Potential automorphy for ternary systems](claims/20261223-tiled.md) proposes simultaneous potential automorphy for regular ternary systems with reciprocal good roots over imaginary CM fields. For cuspidality one irreducible member suffices. Theorem 3 would exclude the plane and triple partition for regular algebraic cuspidal fives at every coefficient prime. The line and four case remains open.

[Potential automorphy with arbitrary determinant](claims/20261222-horizon.md) proposes simultaneous potential automorphy with no determinant normalization under separation and conjugate-image hypotheses. Section 9 proposes irreducibility at every coefficient prime in rank five over imaginary CM fields for cusps without ordinary essential self-duality and with labelled gaps at least four.

[Excluding a split at one coefficient prime](claims/20261222-carve.md) proposes to exclude a decomposition detected at one coefficient prime. A torus argument transports the partition, and a simultaneous lifting argument treats the pieces on a common field. The rank-five application retains conditions on the three-dimensional piece.

[Potential automorphy by integral specialization](claims/20261222-rim.md) proposes a cuspidal realization in the original rank after a finite CM extension, simultaneously for finite lists. The proof assumes separated labels, normalized determinant and reciprocal roots, and independent special linear groups for each system and its ground conjugate.

[Frobenius moments from automorphic tensor products](claims/20261222-sieve.md) proposes first and second trace moments without a polarization assumption for pure systems with strong irreducibility and gaps at least the rank. A first moment argument would exclude the non-essentially-self-dual 1 + 4 split in rank five when the four has gaps of at least four.

[Excluding a plane and a triple in rank five](claims/20261222-bands.md) proposes excluding an irreducible plane plus an irreducible three at every coefficient prime for regular algebraic cuspidal GL(5) over any totally real field. It leaves the line plus four case open.

[Specialization along an orbit of critical points](claims/20261222-sweep.md) proposes an arithmetic tame realization theorem including C3, D4 and G2 at two, F4 and E6 at three, and E8 at five. A comparison on a whole unipotent orbit gives a trace factor determined by its dimension.

[Tame parameters and the choice of hyperspecial vertex](claims/20261222-tame.md) proposes a ramification criterion over the original global function field in the stated characteristic range. The level at a tame place is first congruence at a specified hyperspecial vertex. A three-point example for $\mathrm{SL}_2$ distinguishes all eight combinations of ordinary and shifted vertices.

[Hecke eigensheaves on punctured curves](claims/20261222-mirror.md) proposes geometric realization for arbitrary continuous parameters at good primes and in types B at two and G2 at three. Tame parameters allow reduced level and six extra cases. The construction prescribes all punctures on the initial curve.

[Geometric Langlands at several bad primes](claims/20261222-passage.md) proposes the restricted Hecke-lisse equivalence in all characteristics for B, C3, D4 and G2, at three for F4 and E6, at five for E8, and in every type in genus at most one. It allows repelling directions in a comparison of successive specializations.

[First jets of nilpotent Hecke directions](claims/20261222-firstjet.md) proposes a moving Hecke test and principal flag descent in six bad-prime cases. For SL2 at two it gives a singular support characterization using flags over the function field.

[Excursion operators in the unramified spectrum](claims/20261222-direct.md) proposes a Plancherel description for split connected reductive groups with each unitary central character and a simultaneous diagonalization of the geometric excursion action in measurable coordinates. It retains the geometric occurrence condition at bad primes.

[The Arthur filtration at every prime](claims/20261222-retained.md) proposes rationality, compact intersection and density for the spectral Arthur filtration at every prime for split connected reductive groups. It gives the discrete comparison for semisimple groups. At bad primes the multiplicity count retains an occurrence condition.

[Hecke-lisse Langlands at every good prime](claims/20261222-good.md) proposes full restricted geometric Langlands for the Hecke-lisse category at every good prime, including all type A groups in every characteristic. It gives a separate trace comparison with shtukas at all primes. In the excess dimension range the identification with the geometric nilpotent category remains open.

[Restricted geometric Langlands at good primes](claims/20261222-restricted.md) proposes the full restricted equivalence at all good primes with smooth centre over an arbitrary algebraically closed field. In all characteristics it proposes localization onto the Hecke-lisse category and Hecke detection for ind-objects. The equivalence uses half dimension of the coadjoint cone.

[Dimension of the global nilpotent cone](claims/20261222-excess.md) proposes that in genus at least two the coadjoint cone is half-dimensional exactly in good characteristic with smooth centre. A separate criterion at the principal point and explicit excess bounds distinguish failures of the usual Whittaker test.

[Hecke detection in every characteristic](claims/20261222-index.md) proposes the constructible Hecke criterion and the Laumon consequence for connected reductive groups in all characteristics. A class with support at the diagonal detects entire families of modifications. The relative theorem applies to the nonnilpotent specialization step.

[Short roots in characteristic three](claims/20261222-short.md) proposes cuspidal realization of every semisimple elliptic parameter for split G2 over a global function field in characteristic 3. A coadjoint test uses the short-root PGL3 and corrects the matrix calculation along two long roots.

[Homogeneous vanishing cycles](claims/20261222-micro.md) proposes a comparison of the full graded vanishing stalk and a two-fibre trace formula for every positive weight, including weights divisible by the residue characteristic. The chart and acyclicity assumptions are stated separately.

[Colliding Hecke modifications](claims/20261222-fusion.md) proposes automorphic realization of all elliptic parameters for split E6 at 5, E7 at 5 and 7, and E8 at 7, with reductive and central character consequences. The argument uses a moving eigenline or a collision of points and the separate wild lifting draft.

[Lifting wild local systems](claims/20261222-wild.md) proposes a mixed-characteristic lift for any profinite quotient of a punctured curve with finite wild inertia images, preserving the finite field and the geometric image. One open is proposed for all ranks and wild breaks within fixed bounds, across coefficient primes.

[Global Arthur parameters at ramified places](claims/20261222-simultaneous.md) proposes a simultaneous excursion specialization for each irreducible representation in the full automorphic Hilbert support of any split connected reductive group over a global function field. It gives a local monodromy bound and transfer to general linear groups with all semisimple local values specified.

[The automorphic spectrum in split type A](claims/20261222-typea.md) proposes a full Hilbert decomposition for all split type A groups over global function fields, including arbitrary central quotients and levels. It gives a support rule at exceptional parameters and a separate argument for realizing automorphic forms.

[Finiteness of global packet multiplicities](claims/20261222-rigidity.md) proposes finiteness of Lapid's global multiplicity in every degree over every global field, including nonalgebraic number field cusps. A bound depending only on the degree is proposed for global function fields and for the specified regular classes over CM and totally real fields. The [general number field uniform bound](claims/rigidity.pdf#page=2) remains open in this argument.

[Prescribing cuspidal multiplicities for special linear groups](claims/20261222-multiplicities.md) proposes every exact cuspidal multiplicity from $1$ to $n$ for $\mathrm{SL}_n$ over every global field when $n=2^k\ge4$. It classifies cusps with $n^2$ self twists, gives a Whittaker inversion formula and realizes the whole interval through $n/2$ with the same almost-everywhere data.

[Discrete Arthur packets for special linear groups](claims/20261222-packets.md) proposes the full discrete multiplicity formula for split special linear groups over global function fields at arbitrary level, including residual representations. The proof uses determinant Fourier inversion and normalized self twists.

[When Hecke operators generate the excursion algebra](claims/20261222-generation.md) proposes a classification over every fixed finite field, equivalent to acceptability of a compact form of the target. It also describes the completed Hecke algebra when several parameters have the same Hecke values.

[Unramified realization and the Whittaker coefficient](claims/20261222-realization.md) proposes [realization and spherical transfer](claims/realization.pdf#page=2) for split connected reductive targets over function fields under the full-support characteristic hypotheses, at hyperspecial level everywhere. A common adjoint eigenvector detects when the vacuum Whittaker coefficient can vanish on a nonzero eigenfunction. The [normalized family](claims/realization.pdf#page=7) off that locus allows infinitesimal coefficients. The geometric inputs and the transpose convention are specified for review.

[Joint spherical multiplicities from Arthur parameters](claims/20261222-plancherel.md) proposes a [unitary description](claims/plancherel.pdf#page=2) of the discrete and continuous spectrum for split semisimple groups at hyperspecial level in the stated characteristic range. The [multiplicity formula](claims/plancherel.pdf#page=12) counts the symmetries of each family and distinguishes coincidences of different dimensions. The [transfer corollary](claims/plancherel.pdf#page=14) concerns joint spectral support. The geometric comparison and its inputs require independent review.

[A global triple on the Hilbert spectrum](claims/20261222-enhancement.md) proposes a commuting Weil parameter and algebraic $\mathrm{SL}_2$ above every joint spherical character, including continuous spectral values and limits, for split semisimple groups over function fields at full finite level. The [statement](claims/enhancement.pdf#page=2) is existential over each spherical character. It adapts a recent cuspidal argument, with the changes to specialization and its external inputs still requiring review.

[Arthur orbits on the full Hilbert spectrum](claims/20261222-spectrum.md) proposes [Conjecture 3.1.7 of Gaitsgory, Lafforgue and Raskin](https://arxiv.org/abs/2603.26925) for split connected reductive groups over function fields at every full finite level and in every characteristic. The [argument](claims/spectrum.pdf#page=2) assigns a common orbit to every joint spectral point, including limits. It uses the local discrete result in a recent preprint. A [partition criterion](claims/spectrum.pdf#page=9) separates a common diagonal from a common triple in the linear groups.

[The compact Arthur filtration and spectral projections](claims/20261222-projection.md) proposes the comparison of compact automorphic functions with the Hilbert spectrum in every genus, for split semisimple groups at hyperspecial level under the cited characteristic hypotheses. Its [main theorem](claims/projection.pdf#page=2) addresses the compact intersection, density and discrete quotient together. The [multiplicity consequence](claims/projection.pdf#page=9) counts elliptic parameters even when they have identical spherical values. Both the geometric inputs and the new steps require independent review.

For split semisimple groups over function fields, **which parameters give cusp forms at every place with no ramification?** The [proposed test](claims/formula.pdf) compares a determinant with a polynomial built from Frobenius fixed vectors. It predicts exactly one line for each passing global parameter. The argument on the parameter space is separate from the comparison that transfers the result to automorphic functions. The [review guide](claims/20261221-formula.md) identifies the hypotheses and the steps most likely to change the conclusion.

For split odd orthogonal and symplectic groups, the [all-ranks draft](claims/discrete.pdf) asks how many square-integrable eigenfunctions share a given spherical character. Under the proposed cusp rule, the answer is one for each elliptic Arthur parameter and zero elsewhere. The residual part uses only the lower-rank cusp input. The argument includes repeated labels. Its [review guide](claims/20261221-discrete.md) explains the remaining geometric and analytic checks.

## Where to start

| Question | Manuscript | Evidence and open steps |
|---|---|---|
| Can one match components after changing weights? | [Tensor contacts and automorphy lifting at every prime](claims/coprime.pdf) | [Review guide](claims/20270101-coprime.md) |
| Which lifts on the components through an automorphic witness are automorphic? | [Changing weights and lifting on prescribed components](claims/paired.pdf) | [Review guide](claims/20270101-paired.md) |
| When can one change weights and retain several tame components? | [Trace characters and simultaneous specialization](claims/slot.pdf) | [Review guide](claims/20270101-slot.md) |
| Can prescribed semistable components give the generic Breuil–Schneider norm in every rank? | [Prescribed components and generic invariant norms](claims/fold.pdf) | [Review guide](claims/20270101-fold.md) |
| Which integral Hecke actions detect the Hodge polygon? | [A finite Hecke criterion and integral interpolation](claims/polygon.pdf) | [Review guide](claims/20270101-polygon.md) |
| When does one potentially automorphic member determine companions at every prime? | [Descent, ordinary inputs and twisted poles](claims/companions.pdf) | [Review guide](claims/20270101-companions.md) |
| Can every regular system be decomposed over one potential automorphy field? | [Simultaneous potential automorphy and the pole at one](claims/systems.pdf) | [Review guide](claims/20261231-systems.md) |
| Can both weights and local components change in CM lifting? | [Change of weight and potential automorphy](claims/switch.pdf) | [Review guide](claims/20261231-switch.md) |
| When can different crystalline types share a special component? | [Newton–Hodge contacts and special components](claims/junction.pdf) | [Review guide](claims/20261230-junction.md) |
| Can two algebraic weights be compared at spherical level? | [Two spherical maps and an Euler criterion](claims/weights.pdf) | [Review guide](claims/20261230-weights.md) |
| When can induction retain repeated infinity weights? | [Singular fibres and nonmonomial twists](claims/orbitclass.pdf) | [Review guide](claims/20261230-orbitclass.md) |
| Do arbitrary cusps admit both transfers across a nonnormal cubic? | [Two converse arguments for cubic transfer](claims/triad.pdf) | [Review guide](claims/20261223-triad.md) |
| Function fields | [The principal flag in all characteristics](claims/pinning.pdf) | [Review guide](claims/20261223-pinning.md) |
| Number fields | [Strong induction through rank six](claims/twists.pdf) | [Review guide](claims/20261223-twists.md) |
| Number fields | [Solvable induction and relative twists](claims/angles.pdf) | [Review guide](claims/20261223-angles.md) |
| Number fields | [A plane and a four with a common tensor factor](claims/mixedmean.pdf) | [Review guide](claims/20261223-mixedmean.md) |
| Number fields | [Exterior cubes and the plane plus four partition](claims/polebound.pdf) | [Review guide](claims/20261223-polebound.md) |
| Number fields | [Irreducibility tests for two triples and three planes](claims/sixfold.pdf) | [Review guide](claims/20261223-sixfold.md) |
| Can the rank-six base change argument dispense with both weight tests? | [Solvable base change through rank six](claims/every.pdf) | [Review guide](claims/20261223-every.md) |
| When does a rank-six cusp have base change to a nonnormal intermediate field? | [Solvable base change in rank six](claims/sextic.pdf) | [Review guide](claims/20261223-sextic.md) |
| Which matrices can occur simultaneously at all large primes? | [Adelic maximality and commutator images](claims/adelic.pdf) | [Review guide](claims/20261223-adelic.md) |
| Can irreducibility at one prime imply it at every prime? | [All primes for polarizable cusps](claims/polar.pdf) | [Review guide](claims/20261223-polar.md) |
| Can the exceptional coefficient primes be reduced to a finite set? | [A single-prime argument in ranks four and five](claims/cofinite.pdf) | [Review guide](claims/20261223-cofinite.md) |
| Which rank-five cusps could still have a line? | [A pole test and an exact block criterion](claims/wedge.pdf) | [Review guide](claims/20261223-wedge.md) |
| Which ternary symmetric powers pass the weight test, and what would a lift give at a ramified place? | [Ternary powers and tensor transfers](claims/triangle.pdf) | [Review guide](claims/20261223-triangle.md) |
| Which base changes can one odd-degree extension support? | [Uniform transfer after an odd-degree step](claims/tower.pdf) | [Review guide](claims/20261223-tower.md) |
| When can a rank-three system be realized by a cusp over a larger CM field? | [Ternary systems and the rank-five partition](claims/tiled.pdf) | [Review guide](claims/20261223-tiled.md) |
| Which rank-five cusps could have irreducible attachments at every prime? | [Rank-five irreducibility and potential automorphy](claims/horizon.pdf) | [Review guide](claims/20261222-horizon.md) |
| Can a decomposition at one prime persist? | [Determinants and simultaneous lifting](claims/carve.pdf) | [Review guide](claims/20261222-carve.md) |
| Can the last factor in a potential automorphy argument be removed? | [Integral specialization and cyclic extraction](claims/rim.pdf) | [Review guide](claims/20261222-rim.md) |
| Do tensor product lifts determine prime averages? | [Frobenius moments and a rank-five application](claims/sieve.pdf) | [Review guide](claims/20261222-sieve.md) |
| Can a cuspidal five over a totally real field split as 2 + 3? | [A simultaneous potential automorphy argument](claims/bands.pdf) | [Review guide](claims/20261222-bands.md) |
| What happens when the orbit map loses rank at the residue prime? | [An orbit comparison at six bad-prime pairs](claims/sweep.pdf) | [Review guide](claims/20261222-sweep.md) |
| What level suffices for a tame arithmetic parameter? | [Tame level and an obstruction](claims/tame.pdf) | [Review guide](claims/20261222-tame.md) |
| Which geometric local systems on an open curve admit ramified eigensheaves? | [Geometric realization with ramification](claims/mirror.pdf) | [Review guide](claims/20261222-mirror.md) |
| How far can the full unramified equivalence extend at bad primes? | [Repelling directions and full support](claims/passage.pdf) | [Review guide](claims/20261222-passage.md) |
| When must a principal flag descend to the function field? | [Moving Hecke tests and rational flags](claims/firstjet.pdf) | [Review guide](claims/20261222-firstjet.md) |
| Do excursions separate the lines at a common spherical character? | [Full central characters and excursion lines](claims/direct.pdf) | [Review guide](claims/20261222-direct.md) |
| How much of the Arthur comparison holds at bad primes? | [Local terms and the Arthur filtration](claims/retained.pdf) | [Review guide](claims/20261222-retained.md) |
| What if the prime divides the order of the centre? | [Central extensions and shtuka traces](claims/good.pdf) | [Review guide](claims/20261222-good.md) |
| Can the restricted equivalence be proved with just a dimension bound? | [Restricted equivalence and specialization](claims/restricted.pdf) | [Review guide](claims/20261222-restricted.md) |
| When is the global nilpotent cone half-dimensional? | [Global nilpotent cone and principal excess](claims/excess.pdf) | [Review guide](claims/20261222-excess.md) |
| Can a finite set of Hecke transforms detect nilpotent singular support in every characteristic? | [Hecke detection and the Laumon assertion](claims/index.pdf) | [Review guide](claims/20261222-index.md) |
| Can split G2 parameters be realized in characteristic 3? | [Coadjoint realization test for split G2](claims/short.pdf) | [Review guide](claims/20261222-short.md) |
| Can the microstalk comparison and trace work at every prime? | [Comparison and trace for arbitrary positive weight](claims/micro.pdf) | [Review guide](claims/20261222-micro.md) |
| Where can small-characteristic realization be extended? | [Four exceptional group and prime pairs](claims/fusion.pdf) | [Review guide](claims/20261222-fusion.md) |
| Can ramified parameters lift to characteristic zero on one open? | [Lifting wild local systems](claims/wild.pdf) | [Review guide](claims/20261222-wild.md) |
| Can one global parameter match the given representation at every place? | [Parameters at ramified places](claims/simultaneous.pdf) | [Review guide](claims/20261222-simultaneous.md) |
| How do continuous Arthur families restrict through central quotients? | [Split type A at all levels](claims/typea.pdf) | [Review guide](claims/20261222-typea.md) |
| How many cusps can have the same adjoint data almost everywhere? | [Finiteness and uniform bounds](claims/rigidity.pdf) | [Review guide](claims/20261222-rigidity.md) |
| Which exact cuspidal multiplicities occur over a fixed global field? | [Exact multiplicities over global fields](claims/multiplicities.pdf) | [Review guide](claims/20261222-multiplicities.md) |
| How often does a representation of the split special linear group occur in the discrete spectrum? | [Discrete packets at all levels](claims/packets.pdf) | [Review guide](claims/20261222-packets.md) |
| Which dual groups allow recovery of every excursion from ordinary Hecke values on all curves? | [Hecke generation and its converse](claims/generation.pdf) | [Review guide](claims/20261222-generation.md) |
| When does a Weil parameter give an everywhere spherical automorphic form? | [Everywhere spherical transfer](claims/realization.pdf) | [Review guide](claims/20261222-realization.md) |
| How many independent spectral contributions share the same spherical values? | [Unramified Hilbert multiplicities](claims/plancherel.pdf) | [Review guide](claims/20261222-plancherel.md) |
| Does each joint spherical character admit one global Arthur enhancement? | [Full finite level and the continuous spectrum](claims/enhancement.pdf) | [Review guide](claims/20261222-enhancement.md) |
| Does one good place identify the Arthur orbit throughout the Hilbert spectrum? | [All full finite levels and the split center](claims/spectrum.pdf) | [Review guide](claims/20261222-spectrum.md) |
| Which compact functions span each spectral sum on curves of arbitrary genus? | [Orbit closures and discrete projections](claims/projection.pdf) | [Review guide](claims/20261222-projection.md) |
| Which compact functions lie in each spectral sum over the rational function field? | [All split semisimple types](claims/principal.pdf) | [Hypotheses and localization](claims/20261221-principal.md) |
| Which compact functions project to the specified Arthur summands for GLₙ and PGLₙ? | [Compact Hecke fibers and the Arthur filtration](claims/cyclic.pdf) | [Inputs and exact tests](claims/20261221-cyclic.md) |
| Which induced characters survive the orbit quotient? | [Flags in the trace of Eisenstein series](claims/flagtrace.pdf) | [Geometric inputs and tests](claims/20261221-flagtrace.md) |
| When do singular support and Hilbert space projections pick out exactly the same compact functions? | [Spherical spectrum from translations](claims/bridge.pdf) | [Analytic argument and remaining test](claims/20261221-bridge.md) |
| Can repeated labels or colliding exponents change the predicted discrete multiplicities? | [The spherical discrete spectrum in all ranks](claims/discrete.pdf) | [Finite identity and assumptions](claims/20261221-discrete.md) |
| Which square-integrable forms arise from residues of Eisenstein series? | [Discrete multiplicities and inducing data](claims/chambers.pdf) | [Inputs, recursion and checks](claims/20261221-chambers.md) |
| How large can standard Satake eigenvalues be for the split classical groups? | [Consecutive strings and sharp bounds](claims/strings.pdf) | [Criterion and examples](claims/20261221-strings.md) |
| Which global parameters actually give everywhere spherical cusp forms? | [Proposed general multiplicity formula](claims/formula.pdf) | [Argument and risks](claims/20261221-formula.md) |
| When can several length-two Arthur blocks occur together? | [Several blocks and split SO₇](claims/blocks.pdf) | [Review](claims/20261221-blocks.md) |
| Which Arthur orbits are excluded from the spherical cusp spectrum? | [Dimension obstruction](claims/fiber.pdf) | [Review](claims/20261221-fiber.md) |
| How often do quaternion systems have central zeros? | [Four exact genus-two counts](claims/quaternion.pdf) and [a construction in every genus](claims/triples.pdf) | [Two independent counts](claims/20261221-quaternion.md) · [Geometric construction](claims/20261221-triples.md) |
| Which spherical parameters contribute cusp forms on split SO₅? | [A central-value criterion](claims/occurs.pdf) | [Scope and checks](claims/20261221-occurs.md) |
| How common are non-tempered unramified cusp forms? | [Replacing the Arthur SL₂](claims/exchange.pdf) | [Geometric inputs and review](claims/20261221-exchange.md) |
| How many dense rank-two systems are there? | [Uniform count and joint Hecke moments](claims/supply.pdf) | [Proof checks](claims/20261221-supply.md) |
| Can a pure cuspidal parameter have infinite centralizer? | [A differential criterion](claims/pure.pdf) | [Ramified hypothesis and review](claims/20261221-pure.md) |
| How deep must the twists be in the local converse theorem? | [An explicit rank-three obstruction](claims/breaks.pdf) and [the proposed classification for $p>n$](claims/cutoff.pdf) | [Example](claims/20261221-breaks.md) · [Classification](claims/20261221-cutoff.md) |
| Can one use a single depth when rank and Swan conductor are coprime? | [Single-depth twists](claims/nearby.pdf) | [Review guide](claims/20261221-nearby.md) |
| Can a global converse theorem prescribe where twists are spherical? | [Half-rank twists](claims/flags.pdf) | [Restricted projections and remaining input](claims/20261221-flags.md) |
| Can one recover coefficients from central values at one conductor? | [Twists of degree three](claims/cubic.pdf) | [Hypotheses, bounds and checks](claims/20261221-cubic.md) |
| What is missing over real quadratic fields? | [Unit frequencies](claims/period.pdf) and [vertical accumulation](claims/mesh.pdf) | [Remaining analytic obstruction](claims/20261221-mesh.md) |
| Can a short interval of noisy traces detect a fixed vector? | [Power-sum criterion](ARTHUR.md) | [Conditional theorem](ArthurCounts.lean) · [Replay](arthur-report.txt) |
| What does the formalized spherical calculation say? | [The projective tree and Satake transform](LOCAL.md) | [Lean declarations](matrix.roots) · [Replay](matrix-report.txt) |

The [density draft](claims/exchange.pdf) addresses a question raised in [Gaitsgory, Lafforgue and Raskin, Appendix D.3.3](https://arxiv.org/pdf/2612.29494#page=130). Under the full unramified comparison there, the proposed bound on the non-tempered fraction is $r/(D+1)$. Here $r$ is the rank of the split semisimple group and $D$ counts distinct projectivizations of dense rank-two systems of determinant one. The [companion paper](claims/supply.pdf) gives a proposed uniform estimate for $D$ as the curve varies. Together the arguments predict that the fraction tends to zero for fixed rank as the genus grows, even over a fixed field. Both drafts need review.

The [ellipticity paper](claims/pure.pdf) concerns split semisimple groups over global function fields at arbitrary finite level. It shows how a local differential structure would rule out pure cuspidal parameters with infinite centralizer. **Hypothesis D remains open here.** The application needs a comparison with the excursion action on actual compactly supported functions. [Gaitsgory, Lafforgue and Raskin, §0.7.4](https://arxiv.org/pdf/2612.29494#page=15) discuss the ramified setting. The paper also gives a finite list of operator identities sufficient for the contradiction.

The proposed local classification gives a concrete test case. For two supercuspidals of $\mathrm{GL}_n$ of the same depth $d$ and central character, take $p>n$ and twists through rank $\lfloor n/2\rfloor$. Put $b=nd$. The paper predicts that depth at most $d$ suffices unless $b$ is invertible modulo $n$ and its least positive inverse $i$ exceeds $n/2$. In that case it proposes the sharp cutoff $d+1/(n(n-i))$. For $n=3$ and $d=2/3$ the two cutoffs are $2/3$ and $1$. The [rank-three review guide](claims/20261221-breaks.md) starts with the comparison of epsilon factors.

[All manuscripts](PAPERS.md) · [Detailed results](STATE.md) · [Scope](PROGRAM.md) · [Literature updates](GLOBAL.md) · [Research notes](NOTES.md)

## Reproduce the proofs

Install Lean with elan. The [toolchain](lean-toolchain) selects Lean 4.35.0 and the [Lake manifest](lake-manifest.json) pins Mathlib and its dependencies. From the repository root on a Unix system with Git and Python 3.10 or later, run

```sh
lake exe cache get
python3 -I verify.py -j 2
```

The [combined Lean report](lean-report.txt) records 3,410 selected theorems and 91,872 distinct declarations in their dependency closure, replayed together.


The [combined Python output](python-report.txt) records the numerical and exact examples. Run `python3 -I verify_snapshot.py` from the project root to check file hashes, relative links, manuscript entries and coverage of the selected statements and control scripts in the reports. This quick check reads the saved results. Use the commands above and below to rerun the proofs and calculations.


The [verifier](verify.py) compiles project sources in an empty temporary directory, reads the theorem names from the `*.roots` files, and calls [Replay.lean](Replay.lean). Replay traces dependencies and builds a fresh kernel environment at trust level zero. It rejects unsafe and partial declarations and checks every axiom against an isolated import of `Init`. Only `propext`, `Quot.sound` and `Classical.choice` are permitted. The `-j` option limits simultaneous compiler processes.

For a smaller first run, try `./check_cutoff.sh` and compare its output with [the selected results](cutoff-report.txt). The individual shell scripts write build products locally. They use this checkout by default and accept `QV_MATHLIB_ENV` for an alternative matching Lake project.

## Reproduce the calculations

For the local example, run `python3 -I check_breaks.py`. The full collection includes exact algebra, floating-point comparisons, high-precision numerical experiments and deliberate failures of modified formulas. A finite experiment cannot establish a universal result. The versions used in the combined run are pinned in [requirements.txt](requirements.txt) for Python 3.13.

```sh
python3.13 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
for test in check_*.py
do
    python -I "$test" || exit 1
done
```

To rebuild one paper with Tectonic, run `cd claims` and `tectonic cutoff.tex`. The source and PDF of each paper share the same base name.

## Review

The most useful corrections identify a specific equation, a missing hypothesis, a reproducible counterexample or a difference between a Lean theorem and its proposed application. Please include the commit and manuscript name. Recent preprints are credited where used. No priority claim is intended.
