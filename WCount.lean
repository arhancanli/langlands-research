import WRadii

noncomputable section
namespace QV.Wild

open Finset
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem smaller_list {N : ℕ} {a : K} (h : 0 < N) (s t : Finset ℝ)
    (hs : ‖a‖^(N+1) ∈ s)
    (ht : ∀ y ∈ t, ∃ x : K, ‖x‖ = y ∧ ‖move a N x‖ ∈ s ∧
      ‖a‖^(N+1) < ‖move a N x‖) : t.card < s.card := by
  let f := fun y : ℝ => y^(N+1)
  have ht0 : ∀ y ∈ t, 0 ≤ y := by
    intro y hy
    obtain ⟨x,rfl,_⟩ := ht y hy
    exact norm_nonneg x
  have hf : Set.InjOn f (t : Set ℝ) := by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with hlt|heq|hgt
    · exact False.elim ((pow_lt_pow_left₀ hlt (ht0 x hx) (Nat.succ_ne_zero N)).ne hxy)
    · exact heq
    · exact False.elim ((pow_lt_pow_left₀ hgt (ht0 y hy) (Nat.succ_ne_zero N)).ne hxy.symm)
  have hs' : t.image f ⊆ s.erase (‖a‖^(N+1)) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨x,rfl,hx,hg⟩ := ht z hz
    change ‖x‖^(N+1) ∈ _
    rw [← (larger_fibre h hg).2]
    exact mem_erase.mpr ⟨hg.ne',hx⟩
  rw [← card_image_of_injOn hf]
  exact lt_of_le_of_lt (card_le_card hs') (card_erase_lt_of_mem hs)

theorem terminate {B : Type*} (height : B → ℕ) (step : B → B → Prop)
    (hs : ∀ b, 0 < height b → ∃ c, step b c ∧ height c < height b) (b : B) :
    ∃ c, Relation.ReflTransGen step b c ∧ height c = 0 := by
  induction hn : height b using Nat.strong_induction_on generalizing b with
  | h n ih =>
    by_cases hb : height b = 0
    · exact ⟨b, .refl, hb⟩
    obtain ⟨c,hc,hl⟩ := hs b (Nat.pos_of_ne_zero hb)
    obtain ⟨d,hd,he⟩ := ih (height c) (hn ▸ hl) c rfl
    exact ⟨d,hd.head hc,he⟩

end QV.Wild
