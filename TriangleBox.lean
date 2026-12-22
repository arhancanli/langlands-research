import TrianglePair

noncomputable section
namespace QV.Triangle

/-! Project the two triangles to an interval. The height stride
separates rows, and the positive smaller gap separates columns. -/

def box (a h u w t : ℕ) : Region :=
  fun x => ∃ i j : ℕ, i < w ∧ j < t ∧ u+i*a+j*h=x

def fits (a h u w : ℕ) := ∀ i < w, u+i*a < h

theorem row_unique {h x y i j : ℕ} (hx : x<h) (hy : y<h)
    (e : x+i*h=y+j*h) : x=y ∧ i=j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · have z := Nat.mul_le_mul_right h l
    rw [Nat.succ_mul] at z
    omega
  · subst j; exact ⟨by omega,rfl⟩
  · have z := Nat.mul_le_mul_right h l
    rw [Nat.succ_mul] at z
    omega

theorem box_unique {a h u w i j p q : ℕ} (ha : 0<a) (hd : fits a h u w)
    (hi : i<w) (hp : p<w) (e : u+i*a+j*h=u+p*a+q*h) : i=p ∧ j=q := by
  obtain ⟨r,t⟩ := row_unique (hd i hi) (hd p hp) e
  exact ⟨Nat.eq_of_mul_eq_mul_right ha (Nat.add_left_cancel r),t⟩

theorem tile_pair {a b m : ℕ} (c z : Bool) (ha : 0<a)
    (fit : fits a (stride a b c) 0 (width m z)) :
    tiled a b m (box a (stride a b c) 0 (width m z) (height m z)) := by
  refine ⟨fun o u => u = offset a b m c z o,?_⟩
  constructor
  · intro o u i j t d
    obtain ⟨xx,yy,_⟩ := coordinates c z d
    exact ⟨_,_,xx,yy,by rw [Nat.zero_add,t,projection a b c z d]⟩
  · intro v r
    obtain ⟨x,y,xx,yy,rfl⟩ := r
    obtain ⟨o,i,j,d,rfl,rfl⟩ := coordinate_onto c z xx yy
    exact ⟨o,_,i,j,rfl,d,by rw [Nat.zero_add,projection a b c z d]⟩
  · intro o p u v i j l r t d f g e
    rw [t,f,projection a b c z d,projection a b c z g] at e
    obtain ⟨ex,ey⟩ := box_unique ha fit (coordinates c z d).1 (coordinates c z g).1
      (by rw [Nat.zero_add,Nat.zero_add]; exact e)
    obtain ⟨ep,ei,ej⟩ := coordinate_injective c z d g ex ey
    exact ⟨ep, by rw [t,f,ep],ei,ej⟩

theorem shifted_box {a b m h w t : ℕ} (d : tiled a b m (box a h 0 w t))
    (u : ℕ) : tiled a b m (box a h u w t) := by
  apply transport (translated d u)
  intro x
  constructor
  · rintro ⟨z,⟨i,j,hi,hj,eq⟩,ee⟩
    exact ⟨i,j,hi,hj,by omega⟩
  · rintro ⟨i,j,hi,hj,eq⟩
    exact ⟨_,⟨i,j,hi,hj,rfl⟩,by omega⟩

end QV.Triangle
