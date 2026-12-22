import Mathlib.Data.Nat.Basic

noncomputable section
namespace QV.Triangle

/-! Arithmetic of widths k and k+1. The number of width-(k+1)
pieces is bounded by the total number of pieces. -/

def packs (k n : ℕ) : Prop := ∃ s t : ℕ, t ≤ s ∧ n = s*k+t

theorem widths (k n : ℕ) :
    packs k n ↔ ∃ u v : ℕ, n = u*k+v*(k+1) := by
  constructor
  · rintro ⟨s,t,ht,rfl⟩
    refine ⟨s-t,t,?_⟩
    rw [Nat.mul_add t, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul,
      Nat.sub_add_cancel ht]
  · rintro ⟨u,v,rfl⟩
    refine ⟨u+v,v,by omega,?_⟩
    rw [Nat.add_mul,Nat.mul_add v,Nat.mul_one,Nat.add_assoc]

theorem quotient (k n : ℕ) (hk : 0 < k) :
    packs k n ↔ n % k ≤ n / k := by
  constructor
  · rintro ⟨s,t,ht,rfl⟩
    have h1 : s ≤ (s*k+t)/k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    have h2 : (s*k+t)%k ≤ t := by
      rw [Nat.mul_comm s,Nat.mul_add_mod]
      exact Nat.mod_le _ _
    omega
  · intro h
    exact ⟨n/k,n%k,h,by rw [Nat.mul_comm,Nat.add_comm]; exact (Nat.mod_add_div n k).symm⟩

theorem adjacent (k q : ℕ) (h : packs k (q+1)) :
    (packs k q ∧ packs k (q+1)) ∨ (packs k (q+1) ∧ packs k (q+2)) := by
  obtain ⟨s,t,ht,hq⟩ := h
  by_cases e : t = 0
  · have h0 : s ≠ 0 := by rintro rfl; simp [e] at hq
    exact Or.inr ⟨⟨s,t,ht,hq⟩,s,1,by omega,by omega⟩
  · exact Or.inl ⟨⟨s,t-1,by omega,by omega⟩,s,t,ht,hq⟩

theorem threshold (k n : ℕ) (hk : 0 < k) (hn : (k-1)*k ≤ n) :
    packs k n := by
  rw [quotient _ _ hk]
  have h1 := (Nat.le_div_iff_mul_le hk).mpr hn
  have h2 := Nat.mod_lt n hk
  omega

theorem last_forbidden (k : ℕ) (hk : 2 ≤ k) : ¬ packs k ((k-1)*k-1) := by
  have kp : 0 < k := by omega
  have he : (k-1)*k-1 = (k-1)+k*(k-2) := by
    have : k-1 = k-2+1 := by omega
    rw [this,Nat.add_mul,Nat.one_mul,Nat.mul_comm (k-2)]
    omega
  rw [quotient _ _ kp, he, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ kp,
    Nat.mod_eq_of_lt (by omega : k-1 < k), Nat.div_eq_of_lt (by omega : k-1 < k)]
  omega

end QV.Triangle
