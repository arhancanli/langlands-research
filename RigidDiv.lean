import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Logic.Function.Iterate

/-! In an eigenbasis of strings, deleting the source rows for the kernel and
the target rows for the cokernel has no effect on the shifted divisor.
We recover the full Frobenius multiplicities from this finite difference. -/
namespace QV.Rigidity
open Finset Function

variable {A I J I' J' : Type} [DecidableEq A] [DecidableEq I] [DecidableEq I']
  [Fintype I] [Fintype J] [Fintype I'] [Fintype J']

def mult (r : I → A) (z : A) : ℤ := ∑ i, if r i = z then 1 else 0
def ends (r : I → A) (s : J → I) (z : A) : ℤ :=
  ∑ i ∈ univ \ univ.image s, if r i = z then 1 else 0

theorem put_back (r : I → A) (s : J → I) (hs : Injective s) (z : A) :
    ends r s z + mult (r ∘ s) z = mult r z := by
  have h : univ.image s ⊆ (univ : Finset I) := subset_univ _
  have e := sum_sdiff h (f := fun i => if r i = z then (1:ℤ) else 0)
  rw [sum_image hs.injOn] at e
  exact e

omit [DecidableEq I] [Fintype I] in
theorem edge_shift (r : I → A) (s t : J → I) (f : A → A) (hf : Injective f)
    (h : ∀ j, r (t j) = f (r (s j))) (z : A) :
    mult (r ∘ t) (f z) = mult (r ∘ s) z := by
  simp only [mult,comp_apply,h,hf.eq_iff]

def gammaDiv (r : I → A) (s t : J → I) (f : A → A) (z : A) :=
  ends r s z - ends r t (f z)

theorem telescope (r : I → A) (s t : J → I) (hs : Injective s) (ht : Injective t)
    (f : A → A) (hf : Injective f) (h : ∀ j, r (t j) = f (r (s j))) (z : A) :
    gammaDiv r s t f z = mult r z - mult r (f z) := by
  have h1 := put_back r s hs z
  have h2 := put_back r t ht (f z)
  rw [edge_shift r s t f hf h] at h2
  unfold gammaDiv
  omega

omit [DecidableEq I] in
theorem mult_zero (r : I → A) {z : A} (hz : z ∉ Set.range r) : mult r z = 0 := by
  refine sum_eq_zero fun i _ => ite_eq_right ?_
  exact fun h => hz ⟨i,h⟩

omit [DecidableEq I] [DecidableEq I'] in
theorem difference_injective (r : I → A) (u : I' → A) (f : A → A)
    (hi : ∀ z, Injective (fun m : ℕ => f^[m] z))
    (he : ∀ z, mult r z - mult r (f z) = mult u z - mult u (f z)) :
    mult r = mult u := by
  funext z
  have eq (m : ℕ) : mult r (f^[m] z) - mult u (f^[m] z) =
      mult r z - mult u z := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [iterate_succ_apply']
      have := he (f^[m] z)
      omega
  obtain ⟨w,⟨m,rfl⟩,hw⟩ := (Set.infinite_range_of_injective (hi z)).exists_notMem_finite
    ((Set.finite_range r).union (Set.finite_range u))
  have e := eq m
  rw [mult_zero r (fun h => hw (Or.inl h)),mult_zero u (fun h => hw (Or.inr h))] at e
  omega

theorem recover_raw (r : I → A) (u : I' → A) (s t : J → I) (s' t' : J' → I')
    (hs : Injective s) (ht : Injective t) (hs' : Injective s') (ht' : Injective t')
    (f : A → A) (hf : Injective f) (hi : ∀ z, Injective (fun m : ℕ => f^[m] z))
    (h : ∀ j, r (t j) = f (r (s j))) (h' : ∀ j, u (t' j) = f (u (s' j)))
    (he : gammaDiv r s t f = gammaDiv u s' t' f) : mult r = mult u := by
  refine difference_injective r u f hi fun z => ?_
  rw [← telescope r s t hs ht f hf h z,← telescope u s' t' hs' ht' f hf h' z,he]

end QV.Rigidity
