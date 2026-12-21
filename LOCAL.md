# The spherical transform for PGL₂ over a discretely valued field

Classical mathematics, formalized in Lean. The public reference for the underlying tree calculation is [Casselman, The Bruhat–Tits tree](https://ncatlab.org/nlab/files/CasselmanOnBruhatTitsTree2014.pdf#page=21). This proof constructs the matrix action, the vertex geometry, the finite convolution algebra and its character transform. It makes no claim of priority.

## Precise statement

Let F be a field with a nonarchimedean additive valuation on Fˣ taking integer values and with a uniformizer π of value one. Assume a finite full system of distinct representatives modulo π, including zero. Let q be their count. Let O be the valuation ring, G = GL₂(F), and K the subgroup of matrices which become integral with unit determinant after scalar rescaling. Write V = G/K, o = K. The center acts trivially, and the induced PGL₂(F) action on V is faithful. The digit and valuation data are proved to exist for every F = ℚₚ with p prime, with q=p.

Over an infinite algebraically closed field E of characteristic zero choose a²=q. The E-algebra of finite-row operators on all E-valued functions on V commuting with PGL₂(F) is isomorphic to the algebra of inversion-invariant Laurent polynomials in Z. Its elements identify bijectively with finitely supported K-invariant functions on V. If k is such a kernel and T its operator, then for every z in Eˣ the image of T evaluates to

    Σ_{x ∈ V} k(x) (z/a)^{h(x)},

where h(x) is the valuation of the ratio of diagonal entries of any upper triangular representative of x. In particular, summing over the first sphere transforms to a(Z+Z⁻¹). The measure convention counts right K-cosets with weight one. The proof uses finite sums and does not require a topological construction of Haar measure.

## Proof map

1. [Valued.lean](Valued.lean) takes the minimum m of the valuations of the nonzero entries of A and forms ℓ(A) = ord(det A) − 2m. The determinant gives nonnegativity, products give subadditivity, and the adjugate formula gives inversion symmetry. The zero set is precisely K.
2. [Cartan.lean](Cartan.lean) rescales an entry of minimum valuation to one and moves it to the bottom right. For B = [[b,c],[d,1]], set u = det(B)/πⁿ, where n=ℓ(A). The factorization [[u,c],[0,1]] diag(πⁿ,1) [[1,0],[d,1]] has outer factors in K. Thus ℓ classifies double cosets.
3. [Vertices.lean](Vertices.lean) proves that d(AK,BK)=ℓ(A⁻¹B) is well defined, is a metric in the discrete sense and has a distance-transitive action. [Project.lean](Project.lean) uses conjugation by diag(πⁿ,1) for unbounded n to eliminate one off-diagonal entry of a matrix fixing every vertex. A swap and a shear eliminate the other and force the diagonal entries to agree. The resulting homomorphism from Mathlib's projective group into permutations is injective.
4. [Branches.lean](Branches.lean) proves that the neighbors of o are represented exactly once by diag(1,π) and [[π,r],[0,1]] for the digits r. A determinant divisible by π makes the two reduced columns dependent. The cases of a zero bottom row and a nonzero bottom entry give the two kinds of representative.
5. [MatrixTree.lean](MatrixTree.lean) puts any pair on the diagonal axis. The zero digit moves toward its positive end, all other digits and the extra direction move away. This proves the tree hypotheses used in [Tree.lean](Tree.lean) and [Action.lean](Action.lean), including finite spheres and the operator characterization.
6. [Iwasawa.lean](Iwasawa.lean) makes a matrix upper triangular by an integral column operation, possibly after a column swap. The valuation difference of the diagonal entries is additive there and vanishes on the upper triangular part of K. Consequently h is well defined.
7. [Kernel.lean](Kernel.lean) recovers the finite kernel by testing T against point functions at the root. Every finite K-invariant kernel is covered. The operations satisfy k(TU)(x)=Σ_y k(T)(y) k(U)(g_y⁻¹x), where g_y is a representative of y. The second factor is independent of the representative by K-invariance.
8. [Satake.lean](Satake.lean) evaluates the wave w^{h(x)} on the first sphere, giving qw+w⁻¹. Upper triangular transitivity proves the eigenfunction law at every vertex. Substitution w=z/a identifies the normalized finite sum with the previously constructed polynomial isomorphism on the entire algebra.
9. [Qp.lean](Qp.lean) uses the p-adic valuation, the kernel of reduction on ℤₚ and the natural representatives of ZMod p. The final specialized statements are QV.BT.Qp.pgl_characterization and QV.BT.Qp.satake_sum.

## Reproduction and limits

Run `./check_matrix.sh` in this folder with the pinned environment in STATE.md. It compiles every local source, imports the final module and invokes the empty-kernel checker on the 30 theorem names in [matrix.roots](matrix.roots). See [matrix-report.txt](matrix-report.txt). The finite checks in check_tree.py exercise a separate projective-line model. They are not premises in Lean.

The domain consists of spherical operators, equivalently finite K-invariant coset kernels. No theorem here classifies nonspherical smooth representations, constructs Galois or Weil–Deligne parameters for them, or proves a global lifting theorem.
