import TriangleBox

noncomputable section
namespace QV.Triangle

/-! Stack rectangles vertically and concatenate their widths
horizontally. The same row bound witnesses disjointness. -/

variable {a b m h w t : ℕ}

theorem vertical (fit : fits a h 0 w) (d : tiled a b m (box a h 0 w t)) (n : ℕ) :
    tiled a b m (box a h 0 w (n*t)) := by
  induction n with
  | zero =>
    apply transport tiled_empty
    intro x
    simp [box]
  | succ n ih =>
    have apart : ∀ x, box a h 0 w (n*t) x → box a h (n*t*h) w t x → False := by
      rintro x ⟨i,j,hi,hj,eq⟩ ⟨p,q,hp,_,ee⟩
      have z := (row_unique (fit _ hi) (fit _ hp)
        (show 0+i*a+j*h=0+p*a+(n*t+q)*h by rw [Nat.add_mul];omega)).2
      omega
    apply transport (disjoint_union ih (shifted_box d _) apart)
    intro x
    rw [Nat.succ_mul]
    constructor
    · rintro (⟨i,j,hi,hj,eq⟩|⟨i,j,hi,hj,eq⟩)
      · exact ⟨i,j,hi,by omega,eq⟩
      · exact ⟨i,n*t+j,hi,by omega,by rw [Nat.add_mul];omega⟩
    · rintro ⟨i,j,hi,hj,eq⟩
      by_cases e : j < n*t
      · exact Or.inl ⟨i,j,hi,e,eq⟩
      · have z := Nat.add_mul (j-n*t) (n*t) h
        rw [Nat.sub_add_cancel (by omega)] at z
        exact Or.inr ⟨i,j-n*t,hi,by omega,by omega⟩

theorem horizontal {v : ℕ} (ha : 0<a) (fit : fits a h 0 (w+v))
    (d : tiled a b m (box a h 0 w t)) (e : tiled a b m (box a h 0 v t)) :
    tiled a b m (box a h 0 (w+v) t) := by
  have apart : ∀ x, box a h 0 w t x → box a h (w*a) v t x → False := by
    rintro x ⟨i,j,hi,_,eq⟩ ⟨p,q,hp,_,ee⟩
    have z := (box_unique ha fit (i:=i) (p:=w+p) (j:=j) (q:=q)
      (by omega) (by omega) (by rw [Nat.add_mul];omega)).1
    omega
  apply transport (disjoint_union d (shifted_box e _) apart)
  intro x
  constructor
  · rintro (⟨i,j,hi,hj,eq⟩|⟨i,j,hi,hj,eq⟩)
    · exact ⟨i,j,by omega,hj,eq⟩
    · exact ⟨w+i,j,by omega,hj,by rw [Nat.add_mul];omega⟩
  · rintro ⟨i,j,hi,hj,eq⟩
    by_cases z : i < w
    · exact Or.inl ⟨i,j,z,hj,eq⟩
    · have r := Nat.add_mul (i-w) w a
      rw [Nat.sub_add_cancel (by omega)] at r
      exact Or.inr ⟨i-w,j,by omega,hj,by omega⟩

def common (m : ℕ) := (m+1)*(m+2)

theorem same_height (m : ℕ) (z : Bool) :
    width m z * height m z = common m := by
  cases z
  · exact Nat.mul_comm _ _
  · rfl

theorem tile_width (c z : Bool) (ha : 0<a)
    (fit : fits a (stride a b c) 0 (width m z)) :
    tiled a b m (box a (stride a b c) 0 (width m z) (common m)) := by
  rw [← same_height m z]
  exact vertical fit (tile_pair c z ha fit) _

end QV.Triangle
