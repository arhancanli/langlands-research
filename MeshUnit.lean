import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.ZMod.LocalRing
import OrbitFrame

/-! Unit powers in a split quotient.  The divided difference of the powers
of E is a geometric sum.  At an odd prime its distance from another such
sum is associated to the difference of the indices at every depth. -/
noncomputable section
open Finset
namespace QV.Mesh

variable {p E : ℕ} [hp : Fact p.Prime]

def geom (E n : ℕ) := ∑ i ∈ range n, E^i

theorem geom_eq (hE : 1 < E) (n : ℕ) : geom E n * (E-1) = E^n - 1 := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_succ_of_ne_zero (show E ≠ 0 by omega)
  rw [hx, Nat.succ_sub_one]
  have hh := geom_sum_mul_add x n
  unfold geom
  simp only [Nat.succ_eq_add_one, ← hh, Nat.add_sub_cancel]

theorem geom_val (ho : Odd p) (hE : 1 < E) (hd : p ∣ E-1) (hu : ¬p ∣ E)
    {n : ℕ} (hn : n ≠ 0) : padicValNat p (geom E n) = padicValNat p n := by
  have hz : geom E n ≠ 0 := by
    intro he
    have h := geom_eq hE n
    rw [he, zero_mul] at h
    exact Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hn hE) h.symm
  have h := padicValNat.pow_sub_pow ho hE hd hu hn
  rw [one_pow, ← geom_eq hE n, padicValNat.mul hz (by omega), add_comm] at h
  exact Nat.add_left_cancel h

theorem unit_part (H : ℕ) {n : ℕ} (hn : n ≠ 0) :
    Associated ((p^(padicValNat p n):ℕ) : ZMod (p^(H+1))) (n : ZMod (p^(H+1))) := by
  obtain ⟨a,ha⟩ := pow_padicValNat_dvd (p := p) (n := n)
  have hu : ¬ p ∣ a := by
    rintro ⟨b,hb⟩
    apply pow_succ_padicValNat_not_dvd (p := p) hn
    exact ⟨b,by rw [pow_succ, mul_assoc, ← hb]; exact ha⟩
  have he := congrArg (fun x : ℕ => (x : ZMod (p^(H+1)))) ha
  simp only [Nat.cast_mul] at he
  exact (associated_mul_unit_right _ _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp.out
    (Nat.succ_pos H)).mpr hu)).trans (he.symm ▸ Associated.refl _)

theorem geom_diff (E n m : ℕ) :
    geom E (n+m) = geom E n + E^n * geom E m := by
  simp only [geom, sum_range_add, pow_add, mul_sum]

theorem geom_step (H : ℕ) (ho : Odd p) (hE : 1 < E) (hd : p ∣ E-1) (hu : ¬p ∣ E)
    (n m : ℕ) : Associated
      ((geom E (n+m) : ZMod (p^(H+1))) - geom E n) (m : ZMod (p^(H+1))) := by
  rw [geom_diff, Nat.cast_add, add_sub_cancel_left, Nat.cast_mul]
  by_cases hm : m=0
  · simp [hm,geom]
  have hz : geom E m ≠ 0 := by
    intro he
    have h := geom_eq hE m
    rw [he, zero_mul] at h
    exact Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hm hE) h.symm
  have h1 := unit_part (p := p) H hz
  rw [geom_val ho hE hd hu hm] at h1
  have h2 : IsUnit ((E^n : ℕ) : ZMod (p^(H+1))) := by
    rw [Nat.cast_pow]
    exact ((ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (Nat.succ_pos H)).mpr hu).pow n
  rw [mul_comm]
  exact (associated_mul_unit_right _ _ h2).symm.trans (h1.symm.trans (unit_part H hm))

theorem geom_pairs (H : ℕ) (ho : Odd p) (hE : 1 < E) (hd : p ∣ E-1) (hu : ¬p ∣ E)
    (i j : ZMod (p^(H+1))) :
    Associated ((geom E i.val : ZMod (p^(H+1))) - geom E j.val) (i-j) := by
  rcases le_total j.val i.val with h|h
  · have ht := geom_step H ho hE hd hu j.val (i.val-j.val)
    rwa [Nat.add_sub_of_le h, Nat.cast_sub h, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val] at ht
  · have ht := (geom_step H ho hE hd hu i.val (j.val-i.val)).neg_neg
    rwa [Nat.add_sub_of_le h, Nat.cast_sub h, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, neg_sub, neg_sub] at ht

end QV.Mesh
