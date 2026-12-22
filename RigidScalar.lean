import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Group

/-! A root test on torsion, and two descent calculations.
The torsion calculation includes negative integral weights. -/
namespace QV.Rigidity
variable {G A : Type*} [Group G] [CommGroup A]

omit [Group G] in
theorem torsion_quotient (x y : A) {n k : ℕ} {m : ℤ}
    (ho : orderOf x = n*k) (hk : k ≠ 0) (hy : y^(n*k) = 1)
    (he : y^n = x^m) : (n : ℤ) ∣ m := by
  have hh : x^(m*(k:ℤ)) = 1 := by
    rw [zpow_mul,zpow_natCast,← he,← pow_mul,hy]
  have hd := orderOf_dvd_iff_zpow_eq_one.mpr hh
  rw [ho,Nat.cast_mul] at hd
  exact (mul_dvd_mul_iff_right (by exact_mod_cast hk : (k:ℤ) ≠ 0)).mp hd

theorem torsion_character (χ : G →* A) (g : G) (x : A) {n k : ℕ} {m : ℤ}
    (ho : orderOf x = n*k) (hk : k ≠ 0) (hg : g^(n*k) = 1)
    (he : (χ g)^n = x^m) : (n : ℤ) ∣ m :=
  torsion_quotient x (χ g) ho hk (by rw [← map_pow,hg,map_one]) he

omit [Group G] in
theorem residual_torsion {n : ℕ} {t : ℤ} (x y : A)
    (he : y^n = x^((n:ℤ)*t)) : (y / x^t)^n = 1 := by
  rw [div_pow,he,mul_comm,zpow_mul,zpow_natCast]
  simp

omit [Group G] in
theorem angular_units {n k : ℕ} (x a w : A)
    (h : x^n = a/w) (ha : a^k = 1) (hw : w^k = 1) :
    x^(n*k) = 1 := by rw [pow_mul,h,div_pow,ha,hw,div_one]

def defect (τ : G → G) (χ : G →* A) (x : G) := χ (τ x) / χ x

theorem defect_equal (τ : G → G) (χ η : G →* A) :
    defect τ χ = defect τ η ↔ ∀ x, (χ/η) (τ x) = (χ/η) x := by
  simp only [funext_iff,defect,MonoidHom.div_apply,div_eq_div_iff_mul_eq_mul]
  simp only [mul_comm]

theorem defect_bound {I : Type} [Fintype I] (τ : G → G)
    (X : Finset (G → A)) (χ : I → (G →* A))
    (hx : ∀ i, defect τ (χ i) ∈ X)
    (h : ∀ i j, (∀ x, (χ i / χ j) (τ x) = (χ i / χ j) x) → i = j) :
    Fintype.card I ≤ X.card := by
  let f : I → ↥X := fun i => ⟨_,hx i⟩
  have hf : Function.Injective f := by
    intro i j e
    exact h i j ((defect_equal τ _ _).mp (congrArg Subtype.val e))
  simpa using Fintype.card_le_of_injective _ hf

end QV.Rigidity
