import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
namespace QV.Direct

/-! Recovery of a common change of coordinates from paired scalar
measures. Neither basis is assumed orthogonal. -/
variable {K I V J E R : Type*} [Field K] [AddCommGroup I] [Module K I]
  [AddCommGroup V] [Module K V] [AddCommGroup J] [Module K J]
  [AddCommGroup E] [Module K E]

/-- No choice of right inverse affects the resulting coordinates. -/
theorem common_equivalence (u : I →ₗ[K] V) (v : V →ₗ[K] J)
    (a : I →ₗ[K] E) (b : E →ₗ[K] J)
    (hu : Function.Surjective u) (hv : Function.Injective v)
    (ha : Function.Surjective a) (hb : Function.Injective b)
    (h : ∀ i, v (u i) = b (a i)) :
    ∃! e : V ≃ₗ[K] E, ∀ i, e (u i) = a i := by
  choose s hs using (show ∀ x, ∃ i, u i = x from hu)
  have aux : ∀ x, b (a (s x)) = v x := fun x => by rw [← h, hs]
  let f : V →ₗ[K] E :=
    { toFun := fun x => a (s x)
      map_add' := fun x y => hb (by rw [aux, map_add b, aux, aux, map_add])
      map_smul' := fun c x => hb (by rw [aux, map_smul b, aux, map_smul]; rfl) }
  have fit : ∀ i, f (u i) = a i := fun i => hb ((aux (u i)).trans (h i))
  have hinj : Function.Injective f := by
    intro x y hxy
    apply hv
    exact (aux x).symm.trans ((congrArg b hxy).trans (aux y))
  have hon : Function.Surjective f := by
    intro x
    obtain ⟨i, rfl⟩ := ha x
    exact ⟨u i, fit i⟩
  refine ⟨LinearEquiv.ofBijective f ⟨hinj,hon⟩, fit, ?_⟩
  intro g hg
  ext x
  obtain ⟨i,rfl⟩ := hu x
  exact (hg i).trans (fit i).symm

/-- One equivalence intertwines all insertions, even when the
coefficient arrays are rectangular and the weights are complex. -/
theorem common_diagonalization (u : I →ₗ[K] V) (v : V →ₗ[K] J)
    (a : I →ₗ[K] E) (b : E →ₗ[K] J)
    (hu : Function.Surjective u) (hv : Function.Injective v)
    (ha : Function.Surjective a) (hb : Function.Injective b)
    (h : ∀ i, v (u i) = b (a i))
    (op : R → V →ₗ[K] V) (diag : R → E →ₗ[K] E)
    (hop : ∀ r i, v (op r (u i)) = b (diag r (a i))) :
    ∃ e : V ≃ₗ[K] E, (∀ i, e (u i) = a i) ∧
      ∀ r x, e (op r x) = diag r (e x) := by
  obtain ⟨e,he,_⟩ := common_equivalence u v a b hu hv ha hb h
  refine ⟨e,he,?_⟩
  intro r x
  obtain ⟨i,rfl⟩ := hu x
  obtain ⟨j,hj⟩ := hu (op r (u i))
  apply hb
  rw [← hj, he, he, ← h, hj, hop]

omit [AddCommGroup J] [Module K J] [AddCommGroup E] [Module K E] in
/-- To get a fibre action from a dense algebraic space, its relations
must be respected. An adjoint on a spanning set of tests is enough. -/
theorem induced_operator (u : I →ₗ[K] V) (op : I →ₗ[K] I) (hu : Function.Surjective u)
    (pair : V → J → K) (v : E → J) (dual : E → E)
    (separates : ∀ x y, (∀ t, pair x (v t) = pair y (v t)) → x = y)
    (h : ∀ i t, pair (u (op i)) (v t) = pair (u i) (v (dual t))) :
    ∃! T : V →ₗ[K] V, ∀ i, T (u i) = u (op i) := by
  have eq : ∀ i j, u i = u j → u (op i) = u (op j) := by
    intro i j hij
    apply separates
    intro t
    rw [h,h,hij]
  choose s hs using (show ∀ x, ∃ i, u i = x from hu)
  let f : V →ₗ[K] V :=
    { toFun := fun x => u (op (s x))
      map_add' := fun x y => by
        rw [← map_add u, ← map_add op]
        exact eq _ _ (by rw [hs, map_add, hs, hs])
      map_smul' := fun c x => by
        change _ = c • u (op (s x))
        rw [← map_smul u, ← map_smul op]
        exact eq _ _ (by rw [hs, map_smul, hs]) }
  have fit : ∀ i, f (u i) = u (op i) := fun i => eq _ _ (hs (u i))
  refine ⟨f,fit,?_⟩
  intro g hg
  ext x
  obtain ⟨i,rfl⟩ := hu x
  rw [hg,fit]

end QV.Direct
