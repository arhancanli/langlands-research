import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.End

noncomputable section
namespace QV.Exterior

/-! In a finite orbit of characters a nonzero character of
infinite order fixed by the action cannot be a difference of
two members of the orbit. This is used for the cyclotomic shift. -/

variable {I A : Type*} [AddCommGroup A] (v : I → A)
    (s : Equiv.Perm I) (g : A →+ A) (t : A)

theorem iterate_shift (h : ∀ i, v (s i) = g (v i)) (fix : g t = t)
    (x : I) (hit : v (s x) = v x + t) (n : ℕ) :
    v ((s^n) x) = v x + n • t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,h,ih,map_add,map_nsmul,fix,← h,hit,succ_nsmul]
    rw [add_assoc,add_comm t]

theorem no_fixed_difference [Fintype I] [DecidableEq I]
    (h : ∀ i, v (s i) = g (v i)) (fix : g t = t)
    (nt : ∀ n : ℕ, 0 < n → n • t ≠ 0) (x : I) :
    v (s x) ≠ v x + t := by
  intro hit
  have E := iterate_shift v s g t h fix x hit (orderOf s)
  rw [pow_orderOf_eq_one,Equiv.Perm.one_apply] at E
  exact nt _ (orderOf_pos s) (add_left_cancel (E.symm.trans (add_zero _).symm))

theorem finite_orbit_test [Fintype I] [DecidableEq I]
    (nt : ∀ n : ℕ, 0 < n → n • t ≠ 0)
    (orb : ∀ x y, ∃ s : Equiv.Perm I, ∃ g : A →+ A,
      s x = y ∧ (∀ i, v (s i) = g (v i)) ∧ g t = t) (x y : I) :
    v y ≠ v x + t := by
  obtain ⟨s,g,rfl,h,f⟩ := orb x y
  exact no_fixed_difference _ _ _ _ h f nt x

end QV.Exterior
