import TriangleLayout

noncomputable section
namespace QV.Triangle

/-! Boolean c chooses vertical step b or b+a, and z chooses
width m+2 or m+1. The two copies have opposite orientations.
Their maps to a rectangle give a bijection before projecting
onto the integer line. -/

def width (m : ℕ) (z : Bool) := if z then m+1 else m+2
def height (m : ℕ) (z : Bool) := if z then m+2 else m+1
def stride (a b : ℕ) (c : Bool) := if c then b+a else b

def dx (m : ℕ) (c z o : Bool) :=
  if o then (if c then 0 else if z then 0 else 1) else if c then m+1 else 0

def dy (z o : Bool) := if o then 0 else if z then 1 else 0

def col (m : ℕ) (c z o : Bool) (i j : ℕ) :=
  dx m c z o+i - (if c then dy z o+j else 0)

def row (z o : Bool) (j : ℕ) := dy z o+j

def offset (a b m : ℕ) (c z o : Bool) := dx m c z o*a+dy z o*b

theorem coordinates {m i j : ℕ} {o : Bool} (c z : Bool) (d : cell m o i j) :
    col m c z o i j < width m z ∧ row z o j < height m z ∧
    col m c z o i j+(if c then row z o j else 0) = dx m c z o+i := by
  cases c <;> cases z <;> cases o <;>
    simp [cell, col, row, dx, dy, width, height] at * <;> omega

theorem coordinate_injective {m i j l r : ℕ} {o p : Bool} (c z : Bool)
    (d : cell m o i j) (e : cell m p l r)
    (xx : col m c z o i j = col m c z p l r) (yy : row z o j = row z p r) :
    o=p ∧ i=l ∧ j=r := by
  cases c <;> cases z <;> cases o <;> cases p <;>
    simp [cell, col, row, dx, dy] at * <;> omega

theorem coordinate_onto {m x y : ℕ} (c z : Bool)
    (xx : x < width m z) (yy : y < height m z) :
    ∃ o i j, cell m o i j ∧ col m c z o i j = x ∧ row z o j = y := by
  cases c <;> cases z <;> simp [width,height] at xx yy
  · by_cases h : y < x
    · exact ⟨true,x-1,y,by simp [cell,col,row,dx,dy];omega⟩
    · exact ⟨false,x,y,by simp [cell,col,row,dx,dy];omega⟩
  · by_cases h : y ≤ x
    · exact ⟨true,x,y,by simp [cell,col,row,dx,dy];omega⟩
    · exact ⟨false,x,y-1,by simp [cell,col,row,dx,dy];omega⟩
  · by_cases h : x+y ≤ m
    · exact ⟨true,x+y,y,by simp [cell,col,row,dx,dy];omega⟩
    · exact ⟨false,x+y-(m+1),y,by simp [cell,col,row,dx,dy];omega⟩
  · by_cases h : x+y ≤ m
    · exact ⟨true,x+y,y,by simp [cell,col,row,dx,dy];omega⟩
    · exact ⟨false,x+y-(m+1),y-1,by simp [cell,col,row,dx,dy];omega⟩

theorem projection (a b : ℕ) {m i j : ℕ} (c z : Bool) {o : Bool}
    (d : cell m o i j) :
    offset a b m c z o+i*a+j*b =
      col m c z o i j*a + row z o j*stride a b c := by
  have h := (coordinates c z d).2.2
  calc
    _ = (dx m c z o+i)*a + row z o j*b := by
      rw [offset,row,Nat.add_mul,Nat.add_mul];omega
    _ = _ := by
      rw [← h]
      cases c
      · simp [stride]
      · simp only [stride, ite_true,Nat.add_mul,Nat.mul_add];omega

end QV.Triangle
