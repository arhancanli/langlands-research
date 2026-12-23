import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Int.Defs

noncomputable section
namespace QV.Sixfold

variable {S : Type*} [CommRing S]

theorem common_extension (o : S →+ ℤ) (a b A B : S)
    (ha : o (a*A) = 1) (hb : o (b*B) = 1)
    (haB : o (a*B) = 0) (hbA : o (b*A) = 0) :
    o ((a+b)*(A+B)) = 2 := by
  rw [add_mul,mul_add,mul_add,map_add,map_add,map_add,ha,hb,haB,hbA]
  decide

theorem all_three (o : S →+ ℤ) (a b c A B C : S)
    (ha : o (a*A) = 1) (hb : o (b*B) = 1) (hc : o (c*C) = 1)
    (haB : o (a*B) = 0) (hbA : o (b*A) = 0) (haC : o (a*C) = 0)
    (hcA : o (c*A) = 0) (hbC : o (b*C) = 0) (hcB : o (c*B) = 0) :
    o ((a+b+c)*(A+B+C)) = 3 := by
  have h := common_extension o a b A B ha hb haB hbA
  rw [add_mul, mul_add, mul_add c, map_add, map_add, map_add, h, hc,
    add_mul, mul_add, map_add, map_add, haC,hbC,hcA,hcB]
  decide

theorem cube_bound (o : S →+ ℤ) (p q : S) (h : p=2*q)
    (hp : o p ≤ 1) (hq : o q = 1) : False := by
  rw [h,two_mul,map_add,hq] at hp
  omega

/-- The twisted standard order cancels from the endomorphism test. -/
theorem transfer_unit (o : S →+ ℤ) (d c x : S)
    (h : d = 1+c) (hu : o (x*d)=o x) : o (x*c)=0 := by
  rw [h,mul_add,mul_one,map_add] at hu
  omega

theorem binary_pole (o : S →+ ℤ) (u v : S) (hp : o u = 1)
    (hn : 0 ≤ o v) (hz : o (u+v) = 0) : False := by
  rw [map_add,hp] at hz
  omega

end QV.Sixfold
