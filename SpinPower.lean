import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Nat.GCD.Basic

/-! Recovering spectra from residue powers, including a common scalar. -/
namespace QV.Spin
variable {G : Type*} [Group G] {c : G} {d n m : ℕ} {s t : Multiset G}

def raise (d : ℕ) (s : Multiset G) := s.map (fun x => x^d)

theorem undo (h : d*m % n = 1) (hs : ∀ x ∈ s, x^n = c) :
    (raise d s).map (fun x => x^m * (c^(d*m/n))⁻¹) = s := by
  unfold raise
  rw [Multiset.map_map]
  refine (Multiset.map_congr (f := _) (g := id) rfl ?_).trans (Multiset.map_id _)
  intro x hx
  have decomp : d*m = 1+n*(d*m/n) := by
    exact (Nat.mod_add_div (d*m) n).symm.trans (congrArg (· + n*(d*m/n)) h)
  simp only [Function.comp_apply, id_eq]
  rw [← pow_mul]
  conv => lhs; lhs; arg 2; rw [decomp]
  rw [pow_add, pow_one, pow_mul, hs x hx, mul_inv_cancel_right]

theorem recover (hn : 1 < n) (hd : d.Coprime n)
    (hs : ∀ x ∈ s, x^n = c) (ht : ∀ x ∈ t, x^n = c)
    (he : raise d s = raise d t) : s = t := by
  obtain ⟨m, _, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hd hn
  exact (undo hm hs).symm.trans ((congrArg (Multiset.map (fun x => x^m * (c^(d*m/n))⁻¹)) he).trans
    (undo hm ht))

theorem six_by_odd (hd : d.Coprime 2) (hs : ∀ x ∈ s, x^4 = c)
    (ht : ∀ x ∈ t, x^4 = c) (he : raise d s = raise d t) : s = t :=
  recover (by decide : 1 < 4) (hd.pow_right 2) hs ht he

theorem four_by_six (hd : d.Coprime 6) (hs : ∀ x ∈ s, x^6 = c)
    (ht : ∀ x ∈ t, x^6 = c) (he : raise d s = raise d t) : s = t :=
  recover (by decide) hd hs ht he

end QV.Spin
