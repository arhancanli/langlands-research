import BreakFarey
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Integral spectrum from a sum in the maximal ideal and its first quotient.
The terms are the normalized elementary symmetric terms in (13).
v is a positive discrete valuation, and
second represents level two.  The separate witness is a power of a
primitive value of the character. -/
namespace QV.Breaks

open Finset

variable {R : Type*} [AddCommGroup R] {n b m u i a j c : ℕ}

theorem visible {second : AddSubgroup R} {f : ℕ → R} {s : Finset ℕ}
    (h : ∑ l ∈ s, f l ∉ second) :
    ∃ l ∈ s, f l ∉ second := by
  by_contra! h'
  exact h (second.sum_mem h')

def lowerTerms (n b m u : ℕ) (second : AddSubgroup R) (f : ℕ → R) : Prop :=
  ∀ l ∈ Icc 1 m, f l = 0 ∨
    ∃ v : ℕ, 0 < v ∧ v ≡ l*b [MOD n] ∧ l*(m*b) ≤ m*v + l*(n*u) ∧
      (2 ≤ v → f l ∈ second)

def upperTerms (n b m u : ℕ) (second : AddSubgroup R) (f : ℕ → R) : Prop :=
  ∀ l ∈ Icc 1 m, f l = 0 ∨
    ∃ v : ℕ, 0 < v ∧ l*b+v ≡ 0 [MOD n] ∧ l*(n*u) ≤ m*v + l*(m*b) ∧
      (2 ≤ v → f l ∈ second)

def alternatives (i a j c m u : ℕ) : Prop :=
  (m*a = i*u ∧ i ∣ m) ∨ (m*c = j*u ∧ j ∣ m)

theorem necessary {second : AddSubgroup R} {f : ℕ → R}
    (hc : n.Coprime b) (hm : m < n) (hi : i < n) (hj : j < n)
    (hlo : i*b = n*a+1) (hup : n*c = j*b+1)
    (hs : (n*u < m*b ∧ lowerTerms n b m u second f) ∨
          (m*b < n*u ∧ upperTerms n b m u second f))
    (h : ∑ l ∈ Icc 1 m, f l ∉ second) : alternatives i a j c m u := by
  obtain ⟨l,hl,hn⟩ := visible h
  have hnz : f l ≠ 0 := fun he => hn (he.symm ▸ second.zero_mem)
  rcases hs with ⟨ht,hs⟩ | ⟨ht,hs⟩
  · obtain ⟨v,hv,hcng,hv',h2⟩ := (hs l hl).resolve_left hnz
    have : v = 1 := by have := mt h2 hn; omega
    subst v
    exact Or.inl (lower_depth hc hi hlo hm ht (mem_Icc.mp hl).2 hcng.symm
      (by simpa only [mul_one] using hv'))
  · obtain ⟨v,hv,hcng,hv',h2⟩ := (hs l hl).resolve_left hnz
    have : v = 1 := by have := mt h2 hn; omega
    subst v
    exact Or.inr (upper_depth hc hj hup hm ht (mem_Icc.mp hl).2 hcng
      (by simpa only [mul_one] using hv'))

theorem separate_power {G : Type*} [Monoid G] {x : G} {p k : ℕ}
    (h : ∀ t : ℕ, x ^ t = 1 → p ∣ t)
    (hi : 0 < i) (hm : 0 < m) (he : m = i*k) (hmp : m < p) : x ^ k ≠ 1 := by
  intro hk
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by intro he'; simp [he',mul_zero] at he; omega)
  have := Nat.le_of_dvd hk0 (h k hk)
  have := Nat.le_mul_of_pos_left k hi
  omega

theorem full_spectrum {G : Type*} [Monoid G] {p : ℕ}
    {distinguishes : ℕ → ℕ → Prop}
    (hc : n.Coprime b) (hm : m < n) (hm0 : 0 < m) (hp : n < p)
    (hi : 0 < i) (hj : 0 < j) (hsum : i+j=n)
    (hlo : i*b = n*a+1) (hup : n*c = j*b+1)
    (ht : distinguishes m u → ∃ (second : AddSubgroup R) (f : ℕ → R),
      ((n*u < m*b ∧ lowerTerms n b m u second f) ∨
       (m*b < n*u ∧ upperTerms n b m u second f)) ∧ ∑ l ∈ Icc 1 m, f l ∉ second)
    (hw : ∀ l d, ((l=i ∧ d=a) ∨ (l=j ∧ d=c)) →
      ∃ x : G, (∀ t : ℕ, x ^ t = 1 → p ∣ t) ∧
        ∀ k, m = l*k → u = d*k → x ^ k ≠ 1 → distinguishes m u) :
    distinguishes m u ↔ alternatives i a j c m u := by
  constructor
  · intro h
    obtain ⟨second,f,hs,h⟩ := ht h
    exact necessary hc hm (by omega : i < n) (by omega : j < n) hlo hup hs h
  · have aux : ∀ l d, ((l=i ∧ d=a) ∨ (l=j ∧ d=c)) → 0 < l →
        m*d = l*u ∧ l ∣ m → distinguishes m u := by
      rintro l d hd hl ⟨he,k,hk⟩
      obtain ⟨x,hx,hw⟩ := hw l d hd
      apply hw k hk _ (separate_power hx hl hm0 hk (hm.trans hp))
      apply Nat.eq_of_mul_eq_mul_left hl
      rw [← he,hk,mul_assoc,mul_comm k d]
    exact Or.rec (aux i a (.inl ⟨rfl,rfl⟩) hi) (aux j c (.inr ⟨rfl,rfl⟩) hj)

end QV.Breaks
