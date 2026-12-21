import SwanBudget

/-! Abstract exact local converse. The determinant, gamma product,
Swan and pole observations are separated from the stability and
irreducible converse inputs. -/

namespace QV.Swan
open Multiset

variable {α D G : Type*} [CommGroup D] [CommGroup G]

def factor (g : α → G) (S : Multiset α) : G := (S.map g).prod

theorem factor_single (g : α → G) (C : Multiset α) (x : α) :
    factor g (C + {x}) = factor g C * g x := by simp [factor]

theorem factor_cancel (g : α → G) (C : Multiset α) (x y : α)
    (h : factor g (C + {x}) = factor g (C + {y})) : g x = g y := by
  rw [factor_single, factor_single] at h
  exact mul_left_cancel h

theorem factor_prop (g : α → G) (C : Multiset α) (x y : α) (c : G)
    (h : factor g (C + {x}) = c * factor g (C + {y})) : g x = c * g y := by
  rw [factor_single, factor_single, mul_left_comm c] at h
  exact mul_left_cancel h

variable [DecidableEq α] (d b : α → ℕ) (δ : α → D) (γ : α → α → G)

def stable_high : Prop := ∀ x y z,
  d x = d y → b x = b y → δ x = δ y → 2 * d z * b x < d x * b z → γ z x = γ z y

def irreducible_converse : Prop := ∀ x y,
  d x = d y → δ x = δ y → (∀ z, d z ≤ d x / 2 → γ z x = γ z y) → x = y

omit [DecidableEq α] in
theorem compare_tail (hst : stable_high d b δ γ) (hj : irreducible_converse d δ γ)
    (C : Multiset α) (x y : α) {n B : ℕ}
    (h₀ : 0 < d x) (h₁ : d x ≤ n) (hd : d x = d y) (hb : b x = b y)
    (ht : b x ≤ B) (hdet : factor δ (C + {x}) = factor δ (C + {y}))
    (he : ∀ z, d z ≤ n/2 → b z ≤ B →
        factor (γ z) (C + {x}) = factor (γ z) (C + {y})) : x = y := by
  have e := factor_cancel δ C x y hdet
  refine hj x y hd e ?_
  intro z hz
  by_cases hi : 2 * d z * b x < d x * b z
  · exact hst x y z hd hb e hi
  exact factor_cancel _ _ _ _ (he z (by omega) (needed_budget h₀ (by omega) ht hi))

theorem exact_local (hst : stable_high d b δ γ) (hj : irreducible_converse d δ γ)
    (S T : Multiset α) {n : ℕ} (hn : 2 ≤ n)
    (hs : total d S = n) (ht : total d T = n)
    (hdet : factor δ S = factor δ T)
    (un : α) (hun : d un = 1) (bun : b un = 0)
    (dual : α → α) (hd : ∀ x, d (dual x) = d x) (hb : ∀ x, b (dual x) = b x)
    (hord : factor (γ un) S = factor (γ un) T → total b S = total b T)
    (hpole : ∀ x, factor (γ (dual x)) S = factor (γ (dual x)) T →
      count x S = count x T)
    (he : ∀ z, d z ≤ n/2 → b z ≤ total b S → factor (γ z) S = factor (γ z) T) :
    S = T := by
  have hB := hord (he un (by omega) (by omega))
  have hcount : ∀ x, d x ≤ n/2 → b x ≤ total b S → count x S = count x T :=
    fun x hx bx => hpole x (he (dual x) (by rw [hd]; exact hx) (by rw [hb]; exact bx))
  rcases common_removal d b hs ht rfl hB.symm hcount with h | ⟨C,x,y,hx,hy,hl,hd',hb',hbt⟩
  · exact h
  have hle : d x ≤ n := by
    rw [← hs, hx]
    exact cost_le d (by simp)
  have test := he
  rw [hx,hy] at hdet test ⊢
  rw [compare_tail d b δ γ hst hj C x y (by omega) hle hd' hb'
    (B := total b (C + {x})) (hx ▸ hbt) hdet test]


def rank_two_prop : Prop := ∀ x y c, d x = 2 → d y = 2 → b x = b y → δ x = δ y →
  (∀ z, d z = 1 → b z ≤ (b x + 1) / 2 → γ z x = c * γ z y) → c = 1

theorem remove_scalar (hst : stable_high d b δ γ) (h₂ : rank_two_prop d b δ γ)
    (S T : Multiset α) {n : ℕ} (hn : 2 ≤ n)
    (hs : total d S = n) (ht : total d T = n)
    (hdet : factor δ S = factor δ T) (htot : total b T = total b S)
    (hcount : ∀ x, d x ≤ n/2 → b x ≤ total b S → count x S = count x T)
    (c : G) (he : ∀ z, d z ≤ n/2 → b z ≤ total b S →
      factor (γ z) S = c^(d z) * factor (γ z) T)
    (un : α) (hun : d un = 1) (bun : b un = 0)
    (hchar : ∀ t, ∃ z, d z = 1 ∧ b z = t)
    (extra : total b S = 0 → (∃ x ∈ S, n/2 < d x ∧ 3 ≤ d x) →
      ∃ z, d z = 1 ∧ 0 < b z ∧ factor (γ z) S = c * factor (γ z) T) :
    c = 1 := by
  rcases common_removal d b hs ht rfl htot hcount with h | ⟨C,x,y,hx,hy,hl,hd,hb,hbt⟩
  · have hu := he un (by omega) (by omega)
    rw [hun, pow_one, h] at hu
    exact mul_right_cancel (hu.symm.trans (one_mul _).symm)
  have e : δ x = δ y := factor_cancel δ C x y (by rw [← hx, ← hy]; exact hdet)
  have hh : ∀ z, d z = 1 → b z ≤ total b S → γ z x = c * γ z y := by
    intro z hz bz
    have h := he z (by omega) bz
    rw [hx,hy,hz,pow_one] at h
    exact factor_prop _ _ _ _ _ h
  by_cases htwo : d x = 2
  · exact h₂ x y c htwo (by omega) hb e fun z hz bz => hh z hz (by omega)
  have hd3 : 3 ≤ d x := by omega
  obtain ⟨z,hz,bz,eq⟩ : ∃ z, d z = 1 ∧ 2*1*b x < d x*b z ∧ γ z x = c * γ z y := by
    by_cases hB : total b S = 0
    · obtain ⟨z,hz,bz,eq⟩ := extra hB ⟨x, by rw [hx]; simp, hl, hd3⟩
      rw [hx,hy] at eq
      exact ⟨z,hz,calibrate hd3 (by omega) bz, factor_prop _ _ _ _ _ eq⟩
    · obtain ⟨z,hz,bz⟩ := hchar (total b S)
      exact ⟨z,hz,calibrate hd3 (by omega) (by omega),hh z hz bz.le⟩
  have est := hst x y z hd hb e (by rw [hz]; exact bz)
  exact mul_right_cancel (eq.symm.trans (est.trans (one_mul _).symm))

end QV.Swan
