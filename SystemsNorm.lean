import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.GroupAction.Defs

noncomputable section
namespace QV.Systems

variable {G Z C : Type} [Group G] [Fintype G] [CommGroup Z] [CommGroup C]

def transfer (op : G → (Z →* Z)) (z : Z) : Z := ∏ g, op g z

theorem transfer_invariant (op : G → (Z →* Z)) (z : Z) (g : G)
    (mul : ∀ g h : G, ∀ z : Z, op (g*h) z = op g (op h z)) :
    op g (transfer op z) = transfer op z := by
  unfold transfer
  rw [map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun h => (mul g h z).symm

omit [Group G] in
theorem character_transfer (op : G → (Z →* Z)) (z : Z) (χ : Z →* C)
    (fix : ∀ g, χ (op g z) = χ z) :
    χ (transfer op z) = χ z ^ Fintype.card G := by
  simp [transfer, map_prod, fix]

theorem character_transfer_order (op : G → (Z →* Z)) (z : Z) (χ : Z →* C)
    (fix : ∀ g, χ (op g z) = χ z) {u : C} {a : ℕ} (ha : 0 < a) (hu : χ z = u^a) :
    orderOf (χ (transfer op z)) =
      orderOf u / Nat.gcd (orderOf u) (a * Fintype.card G) := by
  rw [character_transfer op z χ fix, hu, ← pow_mul, orderOf_pow' _ (by
    exact ne_of_gt (Nat.mul_pos ha Fintype.card_pos))]

theorem character_transfer_nontrivial (op : G → (Z →* Z)) (z : Z) (χ : Z →* C)
    (fix : ∀ g, χ (op g z) = χ z) {u : C} {a : ℕ} (ha : 0 < a) (hu : χ z = u^a)
    (big : a * Fintype.card G < orderOf u) :
    χ (transfer op z) ≠ 1 := by
  rw [character_transfer op z χ fix, hu, ← pow_mul]
  intro h
  exact (Nat.not_le.mpr big)
    (Nat.le_of_dvd (Nat.mul_pos ha Fintype.card_pos) (orderOf_dvd_of_pow_eq_one h))

end QV.Systems
