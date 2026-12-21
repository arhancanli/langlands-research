import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! Simultaneous support separation by a single colouring. -/
noncomputable section
namespace QV.RayColor
open Finset
variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

def palettes (s : Finset α) (b : α → Bool) : Finset (α → Bool) :=
  Fintype.piFinset fun p => if p ∈ s then {b p} else univ

theorem allowed {s : Finset α} {b c : α → Bool} :
    c ∈ palettes s b ↔ ∀ p ∈ s, c p = b p := by
  rw [palettes, Fintype.mem_piFinset]
  constructor
  · intro h p hp
    simpa [hp] using h p
  · intro h p
    by_cases hp : p ∈ s
    · simp [hp,h p hp]
    · simp [hp]

theorem palettes_card (s : Finset α) (b : α → Bool) :
    (palettes s b).card = 2 ^ sᶜ.card := by
  rw [palettes, Fintype.card_piFinset]
  calc
   _ = ∏ p : α, if p ∈ sᶜ then (2:ℕ) else 1 := by
     apply prod_congr rfl
     intro p _
     by_cases hp : p ∈ s <;> simp [hp]
   _ = _ := by rw [prod_ite_mem]; simp

theorem total (s : Finset α) (b : α → Bool) {n : ℕ} (h : s.card ≤ n) :
    Fintype.card (α → Bool) ≤ 2^n * (palettes s b).card := by
  rw [palettes_card, Fintype.card_fun, Fintype.card_bool, ← pow_add, card_compl]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem separate (s : ι → Finset α) (b : ι → α → Bool)
    {n : ℕ} (h : ∀ i, (s i).card ≤ n) :
    ∃ c : α → Bool, ∃ r : Finset ι, Fintype.card ι ≤ 2^n * r.card ∧
       ∀ i ∈ r, ∀ p ∈ s i, c p = b i p := by
  classical
  let good (c : α → Bool) := univ.filter (fun i => c ∈ palettes (s i) (b i))
  have hsum : ∑ c : α → Bool, Fintype.card ι ≤ ∑ c : α → Bool, 2^n * (good c).card := by
    calc
      _ = ∑ _i : ι, Fintype.card (α → Bool) := by simp [mul_comm]
      _ ≤ ∑ i : ι, 2^n * (palettes (s i) (b i)).card :=
         sum_le_sum fun i _ => total _ _ (h i)
      _ = _ := by
        rw [← mul_sum, ← mul_sum]
        congr 1
        simp only [good,card_filter]
        rw [sum_comm]
        simp
  obtain ⟨c,_,hc⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨c,good c,hc, fun i hi => allowed.mp (mem_filter.mp hi).2⟩

def supp (a : α → ℕ) : Finset α := univ.filter fun p => 0 < a p

omit [DecidableEq α] in
theorem support_le (a : α → ℕ) : (supp a).card ≤ ∑ p, a p := by
  rw [supp,card_filter]
  apply sum_le_sum
  intro p _
  split <;> omega

theorem split_rows (a b : ι → α → ℕ) {s : ℕ}
    (ha : ∀ i, ∑ p, a i p ≤ s) (hb : ∀ i, ∑ p, b i p ≤ s)
    (hcop : ∀ i p, a i p = 0 ∨ b i p = 0) :
    ∃ c : α → Bool, ∃ r : Finset ι, Fintype.card ι ≤ 4^s * r.card ∧
      ∀ i ∈ r, ∀ p, (c p = true → b i p = 0) ∧ (c p = false → a i p = 0) := by
  have h (i : ι) : (supp (a i) ∪ supp (b i)).card ≤ 2*s := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add ((support_le _).trans (ha i))
      ((support_le _).trans (hb i)))
  obtain ⟨c,r,hcard,hc⟩ := separate (fun i => supp (a i) ∪ supp (b i))
    (fun i p => decide (0 < a i p)) h
  rw [pow_mul] at hcard
  refine ⟨c,r,hcard,?_⟩
  intro i hi p
  constructor
  · intro ht
    by_contra hn
    have he := hc i hi p (mem_union_right _ (by simp [supp,Nat.pos_of_ne_zero hn]))
    have h0 := (hcop i p).resolve_right hn
    simp [ht,h0] at he
  · intro hf
    by_contra hn
    have he := hc i hi p (mem_union_left _ (by simp [supp,Nat.pos_of_ne_zero hn]))
    simp [hf,Nat.pos_of_ne_zero hn] at he

end QV.RayColor
