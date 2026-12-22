import TriangleRun
import TriangleCoins

noncomputable section
namespace QV.Triangle

/-! Before the hit at x+b from a reflected start or at x+b+a
from a direct one, the earlier cells of its residue progression
are filled entirely by bottom rows. -/

variable {a b m L : ℕ} {T : Starts}

theorem only_bottom (h : Layout a b m T (fun z => z<L)) (hab : a < b)
    {x y n s : ℕ} (hx : x < a) (hs : s ≤ 1) (start : s=1 → T true x)
    (hit : y+n*a=x+s*a+b) (inside : y+n*a<L) :
    clean a m T y n := by
  intro r hr
  have step : y+r*a+a ≤ y+n*a := by
    have z := Nat.mul_le_mul_right a hr
    rw [Nat.succ_mul] at z
    omega
  have sa : s*a ≤ a := by
    have z := Nat.mul_le_mul_right a hs
    rwa [Nat.one_mul] at z
  obtain ⟨o,u,i,j,t,c,e⟩ := h.full (show y+r*a < L by omega)
  have z : j=0 := by
    by_contra j0
    have j1 : j=1 := by
      by_contra bad
      have z := Nat.mul_le_mul_right b (show 2 ≤ j by omega)
      omega
    subst j
    rw [Nat.one_mul] at e
    have iz : i=0 := by
      by_contra bad
      have z := Nat.mul_le_mul_right a (show 1 ≤ i by omega)
      rw [Nat.one_mul] at z
      omega
    subst i
    simp only [Nat.zero_mul,Nat.add_zero] at e
    have h1 : s=1 := by
      by_contra bad
      have : s=0 := by omega
      subst s
      simp at hit
      omega
    subst s
    rw [Nat.one_mul] at hit
    have rn : r+1=n := by
      by_contra hh
      have z := Nat.mul_le_mul_right a (show r+2 ≤ n by omega)
      rw [Nat.add_mul] at z
      omega
    have xu : x=u := by rw [← rn,Nat.succ_mul] at hit;omega
    subst u
    cases o
    · exact opposite h x (start rfl) t
    · simp [cell] at c
  subst j
  simp at e
  exact ⟨o,u,i,t,c,e⟩

theorem forced_direct (h : Layout a b m T (fun z => z<L)) (hab : a < b)
    (hm : 2 ≤ m) {x y q : ℕ} (hx : x < a) (hy : y < a)
    (t : T true x) (first : T true y) (eq : y+q*a = x+b) :
    packs (m+1) (q+1) := by
  have c : cell m true 1 1 := by simp [cell]; omega
  have hit : y+(q+1)*a=x+1*a+b := by rw [Nat.succ_mul,Nat.one_mul];omega
  have clean' := only_bottom h hab hx (s:=1) le_rfl (fun _ => t) hit
    (by rw [hit]; simpa using h.inside t c)
  have stop : edge a m T (y+(q+1)*a) := by
    rw [hit]
    intro o u i w d e
    exact boundary_of_higher h t c (by omega) w d (by simpa using e)
  obtain ⟨s,z,v,g⟩ := run h (by omega) y hy 1 le_rfl (fun _ => first)
    _ 0 (by omega) (by omega) clean' stop (by intro j _ ht;omega)
  exact ⟨s,z,by omega,v⟩

theorem forced_back (h : Layout a b m T (fun z => z<L)) (hab : a < b)
    (hm : 2 ≤ m) {x y q f : ℕ} (hx : x < a) (hy : y < a) (hq : 0 < q)
    (t : T false x) (hf : f ≤ 1) (first : f=1 → T true y) (eq : y+q*a=x+b) :
    packs (m+1) (q+f) := by
  have c : cell m false 0 1 := by simp [cell];omega
  have hit : y+q*a=x+0*a+1*b := by simpa using eq
  have clean' := only_bottom h hab hx (s:=0) (by omega) (by omega) (by simpa using eq :
    y+q*a=x+0*a+b) (by rw [hit]; exact h.inside t c)
  have stop : edge a m T (y+q*a) := by
    rw [hit]
    intro o u i w d e
    exact boundary_of_higher h t c (by omega) w d e
  have last : ∀ j, j+1=q → (1:ℕ)=1 → ¬ T false (y+j*a) := by
    intro j e _ bad
    exact not_last h hm t bad (by rw [← e,Nat.succ_mul] at eq;omega)
  obtain ⟨s,z,v,g⟩ := run h (by omega) y hy f hf first
    _ 1 le_rfl (by omega) clean' stop last
  exact ⟨s,z+f,by omega,by omega⟩

end QV.Triangle
