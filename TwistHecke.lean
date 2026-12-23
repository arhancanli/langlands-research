import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.ByContra

noncomputable section
namespace QV.Twists

open Finset

variable {k V A I : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Distinct tuples of eigenvalues separate simultaneous eigenspaces even
when no single operator has a simple spectrum. -/
theorem separate_sum (U : I → V →ₗ[k] V) (b : A → I → k) (x : A)
    (hsep : ∀ y, y ≠ x → ∃ i, b x i ≠ b y i)
    (v : A → V) (h : ∀ y i, U i (v y) = b y i • v y)
    (s : Finset A) (hx : x ∉ s) (hs : v x + ∑ y ∈ s, v y = 0) : v x = 0 := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simpa using hs
  | @insert a s ha ih =>
    have he : a ≠ x := by rintro rfl; exact hx (mem_insert_self _ _)
    obtain ⟨i,hi⟩ := hsep a he
    let w := fun y => (b y i-b a i) • v y
    have hw : ∀ y j, U j (w y)=b y j • w y := by
      intro y j
      dsimp [w]
      rw [map_smul,h,smul_comm]
    have heq : w x + ∑ z ∈ insert a s, w z = 0 := by
      simp only [w,sub_smul,sum_sub_distrib,← h,← map_sum,← smul_sum]
      rw [← add_sub_add_comm,← map_add,← smul_add,hs,map_zero,smul_zero,sub_zero]
    rw [sum_insert ha,show w a=0 by simp [w],zero_add] at heq
    have hh := ih w hw (fun hxx => hx (mem_insert_of_mem hxx)) heq
    exact (smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hi)

theorem permutation_trace [Fintype A] (U : I → V →ₗ[k] V)
    (b : I → k) (hb : Function.Injective b)
    (π : A → I → I) (hπ : Function.Injective π) (x : A)
    (v : A → V) (hv : v x ≠ 0)
    (h : ∀ y i, U i (v y)=b (π y i) • v y) : ∑ y, v y ≠ 0 := by
  classical
  intro hz
  apply hv
  rw [← add_sum_erase _ v (mem_univ x)] at hz
  apply separate_sum U (fun y i => b (π y i)) x _ v h _ (notMem_erase _ _) hz
  intro y hne
  by_contra! he
  exact hne (hπ (funext fun i => hb (he i).symm))

theorem lower_level [Fintype A] (U : I → V →ₗ[k] V)
    (b : I → k) (hb : Function.Injective b)
    (π : A → I → I) (hπ : Function.Injective π) (x : A)
    (v : A → V) (hv : v x ≠ 0)
    (h : ∀ y i, U i (v y)=b (π y i) • v y)
    {W : Type*} [Zero W] (pull : W → V) (pull0 : pull 0=0)
    (w : W) (htrace : pull w = ∑ y, v y) : w ≠ 0 := by
  intro hw
  exact permutation_trace U b hb π hπ x v hv h (htrace.symm.trans (hw ▸ pull0))

end QV.Twists
