import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Cubic

variable {S : Type*} [CommRing S]

theorem remove_plane (a b c d x : S) :
    ((a+b+x)-(c+d+x))-(a-c)+d=b := by ring

theorem pole_formula (o : S →+ ℤ) (s e p l w v x : S)
    (hs : s=p+w+x) (he : e=l+v+x)
    (hu : o s=0) (hu' : o e=0)
    (hp : o p=0) (hv : o v=0) : o w=o l := by
  rw [hs,map_add,map_add,hp] at hu
  rw [he,map_add,map_add,hv] at hu'
  omega

theorem remove_virtual (o : S →+ ℤ) (s e p l w v : S)
    (h : w=(s-e)-(p-l)+v)
    (hu : o s=0) (hu' : o e=0)
    (hp : o p=0) (hv : o v=0) : o w=o l := by
  rw [h,map_add,map_sub,map_sub,map_sub,hu,hu',hp,hv]
  omega

theorem unit_adjoint (o : S →+ ℤ) (d z u : S)
    (he : d=z+u) (h : o d=o z) : o u=0 := by
  rw [he,map_add] at h
  omega

theorem shifted_cube (a b n p q : S) (h : n*(a*b)=1) :
    a*(n*(b*p+b^2*q))=p+b*q := by
  linear_combination (p+b*q)*h

theorem shift_ratio (a b n : S) (h : n*(a*b)=1) :
    a^2*(b^3*n^2)=b := by
  linear_combination (b*(n*a*b+1))*h

theorem dual_contribution (o : S →+ ℤ) (c w w' r : S)
    (hc : c=w+w') (hw : o w=1) (hw' : o w'=o r)
    (hr : o r=0 ∨ o r=1) :
    o c=1 ∨ o c=2 := by
  rw [hc,map_add,hw,hw']
  omega

theorem force_positive (o : S →+ ℤ) (c w w' r : S)
    (hc : c=w+w') (hw : o w=1) (hw' : o w'=o r)
    (hr : o r=0 ∨ o r=1) (hb : o c ≤ 0) : False := by
  have := dual_contribution o c w w' r hc hw hw' hr
  omega

end QV.Cubic
