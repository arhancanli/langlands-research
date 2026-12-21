import ExchangeCount
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Sigma

/-! Simultaneous replacement of several commuting factors. A set of labels,
in a fixed order, avoids the factorial loss of an ordered list. -/
namespace QV.Exchange
open Finset

variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]
variable {r k : ℕ}

def choices (m : ℕ) (forbidden : X → Finset S) :=
  (univ : Finset X).sigma fun a => (univ \ forbidden a).powersetCard m

def records (m : ℕ) (allowed : Y → Finset S) :=
  (univ : Finset Y).sigma fun b => (allowed b).powersetCard m

theorem input_count (a : X → Finset S) (ha : ∀ x, (a x).card ≤ r-k) :
    Fintype.card X * (Fintype.card S - (r-k)).choose k ≤ (choices k a).card := by
  unfold choices
  rw [card_sigma]
  simpa using sum_le_sum (s:=(univ : Finset X))
    (f:=fun _ => (Fintype.card S - (r-k)).choose k)
    (g:=fun x => ((univ \ a x).powersetCard k).card) (fun x _ => by
      rw [card_powersetCard, ← card_univ]
      exact Nat.choose_le_choose k ((Nat.sub_le_sub_left (ha x) _).trans
        (le_card_sdiff _ _)))

omit [Fintype S] [DecidableEq S] in
theorem output_count (b : Y → Finset S) (hb : ∀ y, (b y).card ≤ r) :
    (records k b).card ≤ Fintype.card Y * r.choose k := by
  unfold records
  rw [card_sigma]
  simpa using sum_le_sum (s:=(univ : Finset Y))
    (g:=fun _ => r.choose k)
    (f:=fun y => ((b y).powersetCard k).card) (fun y _ => by
      rw [card_powersetCard]
      exact Nat.choose_le_choose k (hb y))

theorem simultaneous (a : X → Finset S) (b : Y → Finset S)
    (ha : ∀ x, (a x).card ≤ r-k) (hb : ∀ y, (b y).card ≤ r)
    (f : (z : (_x : X) × Finset S) → z ∈ choices k a → Y)
    (labels : ∀ z hz, z.snd ⊆ b (f z hz))
    (recover : ∀ z hz z' hz', f z hz = f z' hz' → z.snd = z'.snd → z.fst = z'.fst) :
    Fintype.card X * (Fintype.card S - (r-k)).choose k ≤ Fintype.card Y * r.choose k := by
  let F : ↥(choices k a) → ↥(records k b) := fun z =>
    ⟨⟨f z.val z.property, z.val.snd⟩,
     mem_sigma.mpr ⟨mem_univ _, mem_powersetCard.mpr ⟨labels _ z.property,
       (mem_powersetCard.mp (mem_sigma.mp z.property).2).2⟩⟩⟩
  have inj : Function.Injective F := by
    rintro ⟨⟨x,s⟩, hx⟩ ⟨⟨y,t⟩, hy⟩ he
    have h1 := congrArg (fun z : ↥(records k b) => z.val.fst) he
    have h2 : s = t := congrArg (fun z : ↥(records k b) => z.val.snd) he
    have h3 : x = y := recover _ hx _ hy h1 h2
    subst y
    subst t
    rfl
  have h := Fintype.card_le_of_injective F inj
  simp only [Fintype.card_coe] at h
  exact (input_count a ha).trans (h.trans (output_count b hb))

theorem fraction {X Y r D : ℕ} (hr : 1 ≤ r) (h : X * (D-(r-1)).choose 1 ≤ Y * r.choose 1) :
    X * (D+1) ≤ (X+Y) * r := by
  simp only [Nat.choose_one_right] at h
  have h₁ := Nat.mul_le_mul_left X (show D+1 ≤ D-(r-1)+r by omega)
  rw [Nat.mul_add X _ r] at h₁
  rw [Nat.add_mul, Nat.add_comm (X*r)]
  exact h₁.trans (Nat.add_le_add_right h _)

end QV.Exchange
