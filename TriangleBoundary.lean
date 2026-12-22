import TriangleLayout

noncomputable section
namespace QV.Triangle

/-! Only the bottom row can reach a position sufficiently early.
The final position can be supplied by a forced higher row. -/

variable {a b m L : ℕ} {T : Starts} {S : Region}

theorem first_hit (h : Layout a b m T (fun v => v < L))
    (hab : a < b) (hm : 1 ≤ m) (hL : 0 < L) (y : ℕ) (hy : y < a) :
    T true y ∨ T false y := by
  obtain ⟨o,u,i,j,w,c,e⟩ := h.full (show 0 < L from hL)
  obtain ⟨u0,_,_⟩ : u=0 ∧ i*a=0 ∧ j*b=0 := by omega
  subst u
  have lt : y < L := by
    cases o
    · have l := h.inside w (show cell m false 0 1 by simp [cell,hm])
      change 0+0*a+1*b < L at l
      simp only [Nat.zero_mul,Nat.one_mul] at l
      omega
    · have l := h.inside w (show cell m true 1 0 by simp [cell,hm])
      change 0+1*a+0*b < L at l
      simp only [Nat.zero_mul,Nat.one_mul] at l
      omega
  obtain ⟨p,v,x,z,t,d,f⟩ := h.full lt
  have hx : x = 0 := by
    by_contra hx
    have := Nat.mul_le_mul_right a (show 1 ≤ x by omega)
    rw [Nat.one_mul] at this
    omega
  have hz : z = 0 := by
    by_contra hz
    have := Nat.mul_le_mul_right b (show 1 ≤ z by omega)
    rw [Nat.one_mul] at this
    omega
  subst x z
  simp at f
  subst v
  cases p
  · exact Or.inr t
  · exact Or.inl t

theorem opposite (h : Layout a b m T S) (u : ℕ) (x : T true u) (z : T false u) :
    False := by
  have bad := h.unique x (show cell m true 0 0 by simp [cell])
    z (show cell m false 0 0 by simp [cell]) rfl
  exact Bool.noConfusion bad.1

theorem not_next (h : Layout a b m T S) (hm : 1 ≤ m)
    {x y : ℕ} (t : T false x) (z : T false y) (e : x+a=y) : False := by
  have bad := h.unique t (show cell m false 1 1 by simp [cell,hm])
    z (show cell m false 0 1 by simp [cell,hm]) (by simp [e])
  have := bad.2.2.1
  omega

theorem not_last (h : Layout a b m T S) (hm : 2 ≤ m)
    {x y : ℕ} (t : T false x) (z : T false y) (e : y+a=x+b) : False := by
  have bad := h.unique t (show cell m false 0 2 by simp [cell,hm])
    z (show cell m false 1 1 by simp [cell];omega)
    (by simp only [Nat.zero_mul,Nat.one_mul];omega)
  have := bad.2.2.1
  omega

theorem boundary_of_start (h : Layout a b m T S) {p : Bool} {v : ℕ} (z : T p v)
    {o u i} (w : T o u) (c : cell m o i 0) (e : u+i*a = v) : i=0 := by
  have start : cell m p 0 0 := by cases p <;> simp [cell]
  exact (h.unique w c z start (by simp [e])).2.2.1

theorem boundary_of_higher (h : Layout a b m T S) {p : Bool} {v l r : ℕ}
    (z : T p v) (d : cell m p l r) (hr : 0 < r)
    {o u i} (w : T o u) (c : cell m o i 0) (e : u+i*a = v+l*a+r*b) : i=0 := by
  have bad := (h.unique w c z d (by simp [e])).2.2.2
  omega

end QV.Triangle
