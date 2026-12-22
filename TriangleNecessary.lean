import TriangleForced
import TriangleStrips

noncomputable section
namespace QV.Triangle

/-! The anchor at a-1 decides which prefix to inspect. In one
orientation it is the first anchor of the counted progression.
In the other it forces the hit immediately beyond that progression. -/

theorem necessary (a b m : ℕ) (ha : 0 < a) (hab : a < b) (hm : 2 ≤ m)
    (h : interval a b m) : allowed m (b/a) (b%a) := by
  obtain ⟨L,hL,T,f⟩ := h
  have first := first_hit f hab (by omega : 1 ≤ m) hL
  let q := b/a
  let r := b%a
  have hq : 0 < q := Nat.div_pos (by omega) ha
  have hr : r<a := Nat.mod_lt b ha
  have hb : b=q*a+r := by
    dsimp only [q,r]
    rw [Nat.mul_comm,Nat.add_comm]
    exact (Nat.mod_add_div b a).symm
  change allowed m q r
  have endlt : a-1 < a := by omega
  rcases first (a-1) endlt with top|bottom
  · left
    let x := a-1-r
    have hx : x<a := by dsimp only [x];omega
    have eq : (a-1)+q*a=x+b := by dsimp only [x];omega
    rcases first x hx with u|v
    · exact forced_direct f hab hm hx endlt u top eq
    · exact forced_back f hab hm hx endlt hq v le_rfl (fun _ => top) eq
  · by_cases z : r=0
    · have eq : (a-1)+q*a=(a-1)+b := by omega
      exact Or.inr ⟨z,forced_back f hab hm endlt endlt hq bottom
        (f:=0) (by omega) (by omega) eq⟩
    · left
      have eq : (r-1)+(q+1)*a=(a-1)+b := by rw [Nat.succ_mul];omega
      exact forced_back f hab hm endlt (by omega) (Nat.succ_pos q) bottom
        (f:=0) (by omega) (by omega) eq

end QV.Triangle
