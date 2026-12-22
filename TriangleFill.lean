import TriangleColumn

noncomputable section
namespace QV.Triangle

/-! Collect one box for every residue class below a. Two nested
Euclidean divisions supply the row and column of each integer. -/

variable {a b m h t : ℕ}

def sectionAt (a h t : ℕ) (u : Fin a) : Region :=
  box a h u.val (lengthAt a h u.val) t

theorem sections_apart (hh : a ≤ h) (u v : Fin a) (x : ℕ)
    (du : sectionAt a h t u x) (dv : sectionAt a h t v x) : u=v := by
  obtain ⟨i,j,hi,_,eq⟩ := du
  obtain ⟨p,q,hp,_,ee⟩ := dv
  have uf := (progression_length u.isLt hh).mpr hi
  have vf := (progression_length v.isLt hh).mpr hp
  exact Fin.ext (row_unique u.isLt v.isLt (row_unique uf vf (eq.trans ee.symm)).1).1

theorem sections_cover (ha : 0<a) (hh : a ≤ h) (x : ℕ) :
    (∃ u : Fin a, sectionAt a h t u x) ↔ x < t*h := by
  have hp : 0<h := by omega
  constructor
  · rintro ⟨u,i,j,hi,hj,eq⟩
    have f := (progression_length u.isLt hh).mpr hi
    have l := Nat.mul_le_mul_right h hj
    rw [Nat.succ_mul] at l
    omega
  · intro hx
    let u : Fin a := ⟨x%h%a,Nat.mod_lt _ ha⟩
    have e : u.val+x%h/a*a=x%h := by
      rw [Nat.mul_comm];exact Nat.mod_add_div _ _
    have r : x%h+x/h*h=x := by
      rw [Nat.mul_comm];exact Nat.mod_add_div _ _
    exact ⟨u,x%h/a,x/h,(progression_length u.isLt hh).mp (by rw [e];exact Nat.mod_lt x hp),
      (Nat.div_lt_iff_lt_mul hp).mpr hx,by rw [e,r]⟩

theorem tile_sections (c : Bool) (ha : 0<a) (hh : a ≤ stride a b c)
    (good : strip m (stride a b c/a) (stride a b c%a)) :
    tiled a b m (fun x => x < common m * stride a b c) := by
  have pieces (u : Fin a) : tiled a b m (sectionAt a (stride a b c) (common m) u) := by
    apply shifted_box
    apply tile_packed c ha (pack_length good)
    intro i hi
    have := (progression_length u.isLt hh).mpr hi
    omega
  exact transport (disjoint_family _ pieces (sections_apart hh)) (sections_cover ha hh)

theorem from_strip (c : Bool) (ha : 0<a) (hab : a ≤ b)
    (good : strip m (stride a b c/a) (stride a b c%a)) : interval a b m := by
  have hh : a ≤ stride a b c := by cases c <;> simp [stride]; omega
  have hp : 0<common m := Nat.mul_pos (by omega) (by omega)
  exact ⟨_,Nat.mul_pos hp (by omega : 0<stride a b c),tile_sections c ha hh good⟩

theorem sufficient (ha : 0<a) (hab : a < b) (good : allowed m (b/a) (b%a)) :
    interval a b m := by
  rcases (criterion _ _ _).mp good with base|long
  · exact from_strip false ha (Nat.le_of_lt hab) base
  · apply from_strip true ha (Nat.le_of_lt hab)
    obtain ⟨eq,ee⟩ := quotient_step a b ha
    simpa [stride,eq,ee] using long

end QV.Triangle
