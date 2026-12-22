# Restricted geometric Langlands at good primes

[Proof draft](restricted.pdf) · [TeX source](restricted.tex) · [Lean statements](../restricted.roots) · [Replay report](../restricted-report.txt)

## Claim under review

[Theorems 1 and 2](restricted.pdf#page=1) propose the full restricted equivalence for a connected reductive group over an algebraically closed field of positive characteristic with ℓ-adic coefficients, ℓ different from the characteristic, on a smooth complete connected curve whenever the geometric coadjoint global nilpotent cone is half-dimensional. In genus at least two the [dimension draft](excess.pdf) gives precisely the good primes with smooth centre. The argument also treats every group on the projective line and SL₂ on ordinary elliptic curves at two. The [elliptic calculation](restricted.pdf#page=12) gives excess one for supersingular curves in that last example. It leaves the equivalence open there.

[Theorem 3](restricted.pdf#page=2) extends the [finite Hecke test](index.pdf) to arbitrary ind-constructible objects, with no prime restrictions. [Theorem 5](restricted.pdf#page=5) proposes a localization onto the Hecke-lisse category in all characteristics. Only the argument for conservativity and the identification with the geometric nilpotent support category use the dimension bound.

## Review order

1. Verify [the supported composite](index.pdf#page=6) and [the class calculation for the chosen flags](index.pdf#page=9). For ind-objects check isolation after base change in the sense of [AGKRRV, Appendix H](https://arxiv.org/pdf/2010.01906v2#page=340), followed by the finite-stage computation of the diagonal cohomology block.
2. Check [the ambient compactness test](restricted.pdf#page=5) using the frame space, then the specialization of the projected fine diagonal. Compare [Gaitsgory and Raskin, §§4–5](https://arxiv.org/pdf/2508.02237v1#page=29) and [AGKRRV, §2.7 and Appendix C](https://arxiv.org/pdf/2012.07665v2#page=28). The proof puts the kernel into the exterior product image on the generic side first.
3. Check the extraction of a constructible perverse subobject of a hypothetical kernel object. [Proposition 10](restricted.pdf#page=8) uses the [finite-slice method of §§2, 6 and 7](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Restricted-Geometric-Langlands-Equivalence-in-Positive-Characteristic-September-24-2026/paper.pdf) with exchange for generic nearby cycles and an arbitrary map to the curve. Verify that the hypersurface still maps smoothly to the opposite bundle stack near the selected critical locus.
4. Check the identification by the projected vacuum and the uses of the coadjoint extension estimate for the trace. The argument avoids using positive-characteristic Eisenstein compatibility to distinguish whole components.

## Verification

After repository setup run `./check_restricted.sh` and `python3 -I check_restricted.py`.

The 18 statements cover [ordinary adjunctions](../RestrictedCounit.lean), [Levi lattices and degrees](../RestrictedLevi.lean) and [the characteristic two calculation](../RestrictedFrob.lean). The [finite controls](../restricted-controls-report.txt) use prime and extension fields, two explicit elliptic cubics, a finite linear model for the gluing equations and splitting types on the projective line. These do not certify the equivalence. The paper and its two companion proofs require expert review.
