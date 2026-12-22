import FusionInvert
import FusionTangent
import FusionConormal

noncomputable section
namespace QV.Fusion

/- The matrix calculation and the symplectic test fit together. -/
variable {R : Type*} [CommRing R]

theorem compatible_value (l : List R) : Compatible (fun X => value X l) := by
  induction l with
  | nil => exact compatible_const 0
  | cons a l ih => exact compatible_add (compatible_const a) (compatible_mul compatible_id ih)

theorem lifted_block (u : Rˣ) (l : List R) {N : R} {n : ℕ} (hn : N ^ n = 0) :
    ∃ X : R, value X (0 :: (u : R) :: l) = N ∧
      (∀ i : ℕ, X ^ i = 0 ↔ N ^ i = 0) ∧
      (∀ Y : R, Y ^ n = 0 → value Y (0 :: (u : R) :: l) = N → Y = X) := by
  obtain ⟨X, hX, hi⟩ := regular_inverse u (compatible_value l) hn
  have h0 : value X (0 :: (u : R) :: l) = N := by
    rw [value,zero_add,value]; exact hX
  refine ⟨X,h0,hi,?_⟩
  intro Y hy hY
  exact unique_nilpotent_solution hy ((hi n).mpr hn)
    (fun b _ => mul_comm X b) (hY.trans h0.symm)

open Module
variable {k V A B : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B]
  {p : V →ₗ[k] A} {q : V →ₗ[k] B}
  {w : A ≃ₗ[k] Dual k A} {u : B ≃ₗ[k] Dual k B}

theorem collision_test {T : Type*} [Ring T] {X a : T} {v : Tˣ}
    {n : ℕ} {l : List T} (hx : X ^ n = 0)
    (hc : ∀ b ∈ (a :: (v : T) :: l), Commute X b)
    (h : maximalRelation p q w u)
    (D : V → T)
    (ht : ∀ z, q z = 0 → variation X X (D z) (a :: (v : T) :: l) = 0)
    (hchart : ∀ z, q z = 0 → D z = 0 → z = 0) :
    Function.Injective q ∧ Function.Surjective p := by
  have hi : Function.Injective q := by
    intro x y he
    have e : q (x - y) = 0 := by rw [map_sub, he, sub_self]
    exact sub_eq_zero.mp
      (hchart (x - y) e (injective_variation hx hx hc (ht _ e)))
  exact ⟨hi,left_submersion h hi⟩

theorem one_point_test (h : maximalRelation p q w u)
    {T : Type*} [AddCommGroup T] [Module k T]
    (J : T →ₗ[k] T) (v : T) (hn : ∀ z, J z = 0 → ∃ a : k, z = a • v)
    (D : V → T) (hj : ∀ z, q z = 0 → J (D z) = 0)
    (hchart : ∀ z, q z = 0 → (∃ a : k, D z = a • v) → z = 0) :
    Function.Injective q ∧ Function.Surjective p := by
  have hi : Function.Injective q := by
    intro x y he
    have e : q (x - y) = 0 := by rw [map_sub, he, sub_self]
    exact sub_eq_zero.mp (hchart (x - y) e (hn _ (hj _ e)))
  exact ⟨hi,left_submersion h hi⟩

end QV.Fusion
