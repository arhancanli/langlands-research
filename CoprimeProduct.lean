import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement

namespace QV.Coprime

variable {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]

/-- Disjoint group orders turn the joint image into the whole product
as soon as both projections are onto. -/
theorem joint (H : Subgroup (A × B)) (cop : Nat.Coprime (Nat.card A) (Nat.card B))
    (ha : ∀ a : A, ∃ b : B, (a,b) ∈ H) (hb : ∀ b : B, ∃ a : A, (a,b) ∈ H) : H = ⊤ := by
  have ua : Nat.card A ∣ Nat.card H := by
    apply Subgroup.card_dvd_of_surjective (f := (MonoidHom.fst A B).comp H.subtype)
    intro a
    obtain ⟨b,h⟩ := ha a
    exact ⟨⟨(a,b),h⟩,rfl⟩
  have ub : Nat.card B ∣ Nat.card H := by
    apply Subgroup.card_dvd_of_surjective (f := (MonoidHom.snd A B).comp H.subtype)
    intro b
    obtain ⟨a,h⟩ := hb b
    exact ⟨⟨(a,b),h⟩,rfl⟩
  apply H.eq_top_of_card_eq
  apply le_antisymm H.card_le_card_group
  rw [Nat.card_prod]
  exact Nat.le_of_dvd Nat.card_pos (cop.mul_dvd_of_dvd_of_dvd ua ub)

variable {C : Type*} [CommGroup C] {d e : ℕ}

theorem common_power (cop : Nat.Coprime d e) {z : C}
    (hd : z ^ d = 1) (he : z ^ e = 1) : z = 1 := by
  apply orderOf_eq_one_iff.mp
  exact (cop.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hd)).eq_one_of_dvd
    (orderOf_dvd_of_pow_eq_one he)

theorem separate (cop : Nat.Coprime d e) (a b a' b' : C)
    (ha : a ^ d = 1) (ha' : a' ^ d = 1)
    (hb : b ^ e = 1) (hb' : b' ^ e = 1)
    (h : a * b = a' * b') : a = a' ∧ b = b' := by
  have eq : a / a' = b' / b := (div_eq_div_iff_mul_eq_mul).mpr (by rw [h,mul_comm a' b'])
  have e1 : a / a' = 1 := common_power cop
    (by rw [div_pow,ha,ha',div_one]) (by rw [eq,div_pow,hb',hb,div_one])
  rw [div_eq_one] at e1
  subst a'
  exact ⟨rfl,mul_left_cancel h⟩

theorem tensor_spectrum {I J : Type*} (cop : Nat.Coprime d e) (a : I → C) (b : J → C)
    (ha : ∀ i, a i ^ d = 1) (hb : ∀ j, b j ^ e = 1)
    (ia : Function.Injective a) (ib : Function.Injective b) :
    Function.Injective (fun t : I × J => a t.1 * b t.2) := by
  intro x y h
  obtain ⟨u,v⟩ := separate cop _ _ _ _ (ha x.1) (ha y.1) (hb x.2) (hb y.2) h
  exact Prod.ext (ia u) (ib v)

end QV.Coprime
