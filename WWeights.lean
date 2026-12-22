import Mathlib.FieldTheory.Finite.Basic

noncomputable section
namespace QV.Wild

variable {G X K : Type*} [Group G] [MulAction G X] [Field K]
  (c : G → X → Kˣ)

def weightRule : Prop := ∀ g h i, c (g*h) i = c g (h • i) * c h i

theorem weight_one (h : weightRule c) (i : X) : c 1 i = 1 := by
  have h' := h 1 1 i
  simp only [one_mul,one_smul] at h'
  exact mul_right_cancel (h'.symm.trans (one_mul _).symm)

theorem weight_power (h : weightRule c) {g : G} {i : X}
    (hi : g • i = i) (n : ℕ) : c (g^n) i = (c g i)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,weight_one c h]
  | succ n ih => rw [pow_succ,pow_succ,h,hi,ih]

theorem weight_fixed {p : ℕ} [Fact p.Prime] [CharP K p]
    (h : weightRule c) {g : G} {i : X} (hi : g • i = i)
    (hg : ∃ d : ℕ, g^(p^d) = 1) : c g i = 1 := by
  obtain ⟨d,hd⟩ := hg
  have he : (c g i)^(p^d)=1 := by rw [← weight_power c h hi,hd,weight_one c h]
  have hc : ((c g i : K)-1)^(p^d)=0 := by
    rw [sub_pow_char_pow, one_pow, ← Units.val_pow_eq_pow_val, he, Units.val_one, sub_self]
  exact Units.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hc))

theorem weight_choice {p : ℕ} [Fact p.Prime] [CharP K p]
    (h : weightRule c) (hg : ∀ g : G, ∃ d : ℕ, g^(p^d) = 1)
    {g b : G} {i : X} (hi : g • i = b • i) : c g i = c b i := by
  have hh : (b⁻¹*g) • i = i := by rw [mul_smul,hi,inv_smul_smul]
  have he := h b (b⁻¹*g) i
  rw [mul_inv_cancel_left,hh,weight_fixed c h hh (hg _),mul_one] at he
  exact he

theorem permutation_frame {p : ℕ} [Fact p.Prime] [CharP K p]
    (h : weightRule c) (hg : ∀ g : G, ∃ d : ℕ, g^(p^d) = 1)
    (i : X) (ht : ∀ j : X, ∃ g : G, g • i = j) :
    ∃ a : X → Kˣ, ∀ g j, a (g • j) = c g j * a j := by
  choose s hs using ht
  refine ⟨fun j => c (s j) i, ?_⟩
  intro g j
  have he : (s (g • j)) • i = (g*s j) • i := by rw [hs,mul_smul,hs]
  dsimp only
  rw [weight_choice c h hg he,h,hs]

end QV.Wild
