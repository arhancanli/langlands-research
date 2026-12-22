import TriangleStack
import TriangleStrips

noncomputable section
namespace QV.Triangle

/-! Build each progression in one row from widths m+1 and m+2.
The number of entries in each such progression follows by division. -/

variable {a b m h w t : ℕ}

theorem fits_shrink {u v : ℕ} (fit : fits a h u w) (le : v ≤ w) :
    fits a h u v := fun i hi => fit i (Nat.lt_of_lt_of_le hi le)

theorem tile_packed (c : Bool) (ha : 0<a) (good : packs (m+1) w)
    (fit : fits a (stride a b c) 0 w) :
    tiled a b m (box a (stride a b c) 0 w (common m)) := by
  obtain ⟨s,t,ts,rfl⟩ := good
  induction s generalizing t with
  | zero =>
    apply transport tiled_empty
    intro x
    simp [box,show t=0 by omega]
  | succ s ih =>
    rw [Nat.succ_mul] at fit ⊢
    cases t with
    | zero =>
      rw [show s*(m+1)+(m+1)+0=s*(m+1)+0+width m true by simp [width]] at fit ⊢
      exact horizontal ha fit (ih 0 (by omega) (fits_shrink fit (by omega)))
        (tile_width c true ha (fits_shrink fit (by omega)))
    | succ t =>
      rw [show s*(m+1)+(m+1)+t.succ=s*(m+1)+t+width m false by
        simp [width]; omega] at fit ⊢
      exact horizontal ha fit (ih t (by omega) (fits_shrink fit (by omega)))
        (tile_width c false ha (fits_shrink fit (by omega)))

def lengthAt (a h u : ℕ) := if u < h%a then h/a+1 else h/a

theorem progression_length {u i : ℕ} (hu : u<a) (hh : a ≤ h) :
    u+i*a < h ↔ i < lengthAt a h u := by
  have eq : h/a*a+h%a=h := by
    rw [Nat.mul_comm,Nat.add_comm];exact Nat.mod_add_div h a
  have hr := Nat.mod_lt h (by omega : 0<a)
  have hq := Nat.div_pos hh (by omega : 0<a)
  have sides : u+(lengthAt a h u-1)*a < h ∧ h ≤ u+lengthAt a h u*a := by
    unfold lengthAt
    split
    next e =>
      have z := long_count a (h/a) (h%a) u hr e
      rw [eq] at z
      simpa using z
    next e =>
      have z := short_count a (h/a) (h%a) u hu (by omega) hq
      rw [eq] at z
      exact z
  constructor
  · intro hi
    by_contra c
    have := Nat.mul_le_mul_right a (show lengthAt a h u ≤ i by omega)
    omega
  · intro hi
    have := Nat.mul_le_mul_right a (show i ≤ lengthAt a h u-1 by omega)
    omega

theorem pack_length {u : ℕ} (p : strip m (h/a) (h%a)) :
    packs (m+1) (lengthAt a h u) := by
  unfold lengthAt
  split
  next hu => exact p.2 (by omega)
  next => exact p.1

end QV.Triangle
