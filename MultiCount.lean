import MultiArrow
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-! Exact counts of invertible matrices, in arbitrary size. All
dimensions in the first family use the same free positions. -/
namespace QV.Multiplicities
open Matrix Finset
abbrev Bit := ZMod 2
variable {k : ℕ}

theorem bit_sum (f : Bit → ℕ) : (∑ x, f x) = f 0 + f 1 := by
  have h : (univ : Finset Bit) = {0,1} := by decide +kernel
  rw [h,sum_insert (by decide),sum_singleton]

theorem digit_flip : ∀ a : Bit, (1+a).val + a.val = 1 := by decide +kernel

def hits (b : Fin (k+1) → Bit) : ℕ := ∑ u : Fin k → Bit, (arrow b u).det.val

theorem count_as_card (b : Fin (k+1) → Bit) :
    hits b = #{u : Fin k → Bit | (arrow b u).det ≠ 0} := by
  have hv : ∀ a : Bit, a.val = if a ≠ 0 then 1 else 0 := by decide +kernel
  simp only [hits,hv,← card_filter]

theorem split_word (f : (Fin (k+1) → Bit) → ℕ) :
    (∑ u, f u) = (∑ v : Fin k → Bit, f (Fin.cons 0 v)) +
      (∑ v : Fin k → Bit, f (Fin.cons 1 v)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Bit)) f,
    Fintype.sum_prod_type,bit_sum]
  rfl

theorem zero_head (b : Fin (k+1) → Bit) :
    hits (k := k+1) (Fin.cons 0 b) = hits b := by
  unfold hits
  rw [split_word]
  simp [arrow_step]

theorem one_head (b : Fin (k+1) → Bit) :
    hits (k := k+1) (Fin.cons 1 b) + hits b = 2^(k+1) := by
  unfold hits
  rw [split_word,add_assoc,← sum_add_distrib]
  simp only [arrow_step,Fin.cons_zero,Fin.tail_cons,zero_mul,add_zero,
    one_mul,digit_flip]
  simp [ZMod.card, pow_succ, mul_two, show (1 : Bit).val = 1 by rfl]

theorem single_column (b : Fin 1 → Bit) : hits (k := 0) b = (b 0).val := by
  unfold hits
  simp only [arrow_last, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, pow_zero, one_smul]

/-- A fixed subspace (all superdiagonal slots) gives every size
between zero and the number of binary words by varying only constants. -/
theorem simultaneous (k t : ℕ) (ht : t ≤ 2^k) :
    ∃ b : Fin (k+1) → Bit, hits b = t := by
  induction k generalizing t with
  | zero =>
    rw [pow_zero] at ht
    have h : t = 0 ∨ t = 1 := by omega
    rcases h with rfl | rfl
    · exact ⟨fun _ => 0, (single_column _).trans rfl⟩
    · exact ⟨fun _ => 1, (single_column _).trans rfl⟩
  | succ k ih =>
    by_cases h : t ≤ 2^k
    · obtain ⟨b,hb⟩ := ih t h
      exact ⟨Fin.cons 0 b, (zero_head b).trans hb⟩
    · rw [pow_succ] at ht
      obtain ⟨b,hb⟩ := ih (2^k*2-t) (by omega)
      refine ⟨Fin.cons 1 b,?_⟩
      have e := one_head b
      rw [pow_succ,hb] at e
      omega

/-- The last entry of the first column can also be a free variable.
All earlier entries of this column are constant. -/
def freeLast (b : Bit → Fin (k+1) → Bit) : Prop :=
  (∀ z, b z (Fin.last k) = z) ∧
  (∀ z w, ∀ i : Fin k, b z i.castSucc = b w i.castSucc)

theorem freeLast_cons {b : Bit → Fin (k+1) → Bit} (h : freeLast b) (c : Bit) :
    freeLast (k := k+1) (fun z => Fin.cons c (b z)) := by
  constructor
  · intro z
    rw [show Fin.last (k+1) = (Fin.last k).succ by rfl]
    simp only [Fin.cons_succ,h.1]
  · intro z w i
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [show i.succ.castSucc = i.castSucc.succ by rfl]
      simp only [Fin.cons_succ,h.2 z w]

theorem free_injective {b : Bit → Fin (k+1) → Bit} (h : freeLast b) :
    Function.Injective (fun p : Bit × (Fin k → Bit) => arrow (b p.1) p.2) := by
  rintro ⟨z,u⟩ ⟨w,v⟩ e
  change arrow (b z) u = arrow (b w) v at e
  have he := congrArg (fun M : Matrix (Fin (k+1)) (Fin (k+1)) Bit =>
    M (Fin.last k) 0) e
  have ez : z = w := by simpa [arrow, h.1] using he
  subst w
  rw [arrow_param _ e]

theorem odd_sizes (k t : ℕ) (ht : t < 2^(k+1)) (ho : t % 2 = 1) :
    ∃ b : Bit → Fin (k+1) → Bit, freeLast b ∧ (∑ z, hits (b z)) = t := by
  induction k generalizing t with
  | zero =>
    have he : t = 1 := by norm_num at ht; omega
    refine ⟨fun z _ => z,⟨fun _ => rfl, fun _ _ i => Fin.elim0 i⟩,?_⟩
    rw [bit_sum,single_column,single_column,he]
    rfl
  | succ k ih =>
    by_cases h : t < 2^(k+1)
    · obtain ⟨b,hb,e⟩ := ih t h ho
      refine ⟨_,freeLast_cons hb 0,?_⟩
      simp only [zero_head,e]
    · have hs : 2^(k+1) = 2^k*2 := pow_succ _ _
      have hl : 2^(k+1+1) = 2^(k+1)*2 := pow_succ _ _
      obtain ⟨b,hb,e⟩ := ih (2^(k+1+1)-t) (by omega) (by omega)
      refine ⟨_,freeLast_cons hb 1,?_⟩
      rw [bit_sum] at e ⊢
      have h0 := one_head (b 0)
      have h1 := one_head (b 1)
      omega

end QV.Multiplicities
