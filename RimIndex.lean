import Mathlib.GroupTheory.Index
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic

noncomputable section
namespace QV.Rim

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

/-- It suffices that every subgroup containing the elements killed by p
be the entire group. -/
def GeneratedAt (G : Type*) [Group G] (p : ℕ) : Prop :=
  ∀ H : Subgroup G, (∀ x : G, x ^ p = 1 → x ∈ H) → H = ⊤

theorem small_index (hp : p.Prime) (gen : GeneratedAt G p)
    (H : Subgroup G) (h : H.index < p) : H = ⊤ := by
  apply gen
  intro x hx
  obtain ⟨n, hn, le, hn'⟩ :=
    H.exists_pow_mem_of_index_ne_zero H.index_ne_zero_of_finite x
  have hc : Nat.Coprime n p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt hn (le.trans_lt h)
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hp.one_lt
  have hxp : x^(n*m) = x := calc
    _ = x^(n*m%p+p*(n*m/p)) := by rw [Nat.mod_add_div]
    _ = x := by rw [pow_add, hm, pow_mul, hx]; simp
  rw [← hxp, pow_mul]
  exact H.pow_mem hn' m

/-- A proper subgroup is smaller than the projective simple quotient
whenever the order of the center is less than p. -/
theorem normalizer_bound (hp : p.Prime) (gen : GeneratedAt G p)
    (H : Subgroup G) (hne : H ≠ ⊤)
    (q z : ℕ) (card : Nat.card G = q*z) (hz : z < p) :
    Nat.card H < q := by
  have hi : p ≤ H.index := le_of_not_gt fun h => hne (small_index hp gen H h)
  have eq := H.card_mul_index
  have pos : 0 < Nat.card H := Nat.card_pos
  have lt : Nat.card H * z < q * z := by
    rw [← card, ← eq]
    exact Nat.mul_lt_mul_of_pos_left (hz.trans_le hi) pos
  exact Nat.lt_of_mul_lt_mul_right lt

/-- A bounded-index product obtained by reducing the conjugates of
a unipotent one-parameter subgroup therefore fills the whole group. -/
theorem fill_group (hp : p.Prime) (gen : GeneratedAt G p)
    (H : Subgroup G) {a d b : ℕ}
    (many : a ≤ Nat.card H * b) (total : Nat.card G ≤ a*d)
    (h : b*d < p) : H = ⊤ := by
  apply small_index hp gen
  have le : H.index ≤ b*d := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := H))
    rw [H.card_mul_index, ← Nat.mul_assoc]
    exact total.trans (Nat.mul_le_mul_right _ many)
  exact le.trans_lt h

end QV.Rim
