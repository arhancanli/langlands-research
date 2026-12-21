import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A fixed-space estimate for triangular twists. The operator on the
multiplicity space is arbitrary, including nonsemisimple operators. -/
namespace QV.Fiber
open LinearMap Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {n : ℕ}

theorem step_bound (W : Submodule k (Fin n → V))
    (i : Fin n) (D : V →ₗ[k] V) (h : ∀ x ∈ W, D (x i) = 0) :
    finrank k W ≤ finrank k D.ker +
      finrank k ↥(W ⊓ (LinearMap.proj i : (Fin n → V) →ₗ[k] V).ker) := by
  let p : (Fin n → V) →ₗ[k] V := LinearMap.proj i
  let f := p.comp W.subtype
  have hr : f.range ≤ D.ker := by
    rintro _ ⟨x, rfl⟩
    exact h x x.property
  let g := W.subtype.comp f.ker.subtype
  have hg : Function.Injective g :=
    W.injective_subtype.comp f.ker.injective_subtype
  have hi : g.range ≤ W ⊓ p.ker := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x.val.property, x.property⟩
  rw [← f.finrank_range_add_finrank_ker, ← finrank_range_of_inj hg]
  exact Nat.add_le_add (Submodule.finrank_mono hr) (Submodule.finrank_mono hi)

/-- On vectors whose first j coordinates vanish, the j-th equation
has diagonal part D. No assumption on the earlier columns is needed. -/
theorem flag_bound (D : V →ₗ[k] V)
    (W : Submodule k (Fin n → V))
    (h : ∀ x ∈ W, ∀ i : Fin n, (∀ l : Fin n, l.val < i.val → x l = 0) → D (x i) = 0)
    (j : ℕ) (hj : j ≤ n) (hz : ∀ x ∈ W, ∀ i : Fin n, i.val < j → x i = 0) :
    finrank k W + j * finrank k D.ker ≤ n * finrank k D.ker := by
  induction hj using Nat.decreasingInduction generalizing W with
  | self =>
    have hW : W = ⊥ := eq_bot_iff.mpr (fun x hx =>
      show x = 0 from funext fun i => hz x hx i i.isLt)
    simp [hW]
  | of_succ j hj ih =>
    let a : Fin n := ⟨j,hj⟩
    let U := W ⊓ (LinearMap.proj a : (Fin n → V) →ₗ[k] V).ker
    have hU : ∀ x ∈ U, ∀ i : Fin n, i.val < j+1 → x i = 0 := by
      intro x hx i hi
      by_cases h' : i.val < j
      · exact hz x hx.1 i h'
      · have he : i = a := Fin.ext (show i.val = j by omega)
        rw [he]
        exact hx.2
    have hs : finrank k W ≤ finrank k D.ker + finrank k U :=
      step_bound W a D (fun x hx => h x hx a (hz x hx))
    have hu := ih U (fun x hx => h x hx.1) hU
    rw [Nat.succ_mul] at hu
    omega

theorem twisted_fixed_bound (F : V →ₗ[k] V)
    (T : (Fin n → V) →ₗ[k] (Fin n → V))
    (h : ∀ x (i : Fin n), (∀ l : Fin n, l.val < i.val → x l = 0) → T x i = F (x i)) :
    finrank k ↥(T - (LinearMap.id : (Fin n → V) →ₗ[k] (Fin n → V))).ker ≤ n * finrank k ↥(F - (LinearMap.id : V →ₗ[k] V)).ker := by
  have eqn : ∀ x ∈ (T - (LinearMap.id : (Fin n → V) →ₗ[k] (Fin n → V))).ker, ∀ i : Fin n,
      (∀ l : Fin n, l.val < i.val → x l = 0) → (F - (LinearMap.id : V →ₗ[k] V)) (x i) = 0 := by
    intro x hx i hi
    have hfix : T x = x := sub_eq_zero.mp hx
    exact sub_eq_zero.mpr ((h x i hi).symm.trans (congrFun hfix i))
  simpa using flag_bound _ _ eqn 0 (Nat.zero_le _) (fun _ _ _ h0 => by omega)

end QV.Fiber
