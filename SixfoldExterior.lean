import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Sixfold

variable {K : Type*} [CommRing K]

/-- Elementary symmetric trace at a single Frobenius power. -/
def e : ℕ → List K → K
  | 0, _ => 1
  | _+1, [] => 0
  | n+1, x::xs => x * e n xs + e (n+1) xs

theorem exterior_triples (x y z u v w : K) :
    e 3 [x,y,z,u,v,w] = x*y*z + u*v*w + (x*y+x*z+y*z)*(u+v+w) +
      (u*v+u*w+v*w)*(x+y+z) := by
  simp only [e]
  ring

theorem reciprocal_triple (a x y z X Y Z : K) (ha : a=x*y*z)
    (hx : x*X=1) (hy : y*Y=1) (hz : z*Z=1) :
    x*y+x*z+y*z = a*(X+Y+Z) := by
  rw [ha]
  linear_combination -y*z*hx - x*z*hy - x*y*hz

theorem twisted_cube (a b d p q P Q : K) (ha : d*a=1) :
    d*(a+b+a*P*q+b*Q*p) = 1+d*b+P*q+d*b*p*Q := by
  linear_combination (1+P*q)*ha

theorem exterior_remove_plane (x y u v p q : K) :
    e 2 [x,y,u,v,p,q] - (x+y)*(x+y+u+v+p+q) + ((x+y)^2-x*y) =
      u*v+p*q+(u+v)*(p+q) := by
  simp only [e]
  ring

theorem mixed_square (b c d u v U V z : K) (hb : b=u*v) (hd : d*b=1)
    (hu : u*U=1) (hv : v*V=1) :
    d*(b+c+(u+v)*z) = 1+d*c+(U+V)*z := by
  have hr : u+v = b*(U+V) := by
    rw [hb]
    linear_combination -v*hu - u*hv
  rw [hr]
  linear_combination (1+(U+V)*z)*hd

theorem tensor_exterior (u v p q a : K) (hu : u*v=a) (hp : p*q=a) :
    e 2 [u*p,u*q,v*p,v*q] = a*(2*a+u^2+v^2+p^2+q^2) := by
  simp only [e]
  linear_combination (p^2+q^2+2*p*q)*hu + (u^2+v^2+2*a)*hp

theorem end_four (x X y Y : K) (hx : x*X=1) (hy : y*Y=1) :
    1+e 2 [1,1,x,X,y,Y] = (2+x+X)*(2+y+Y) := by
  simp only [e]
  linear_combination hx + hy

theorem exterior_of_exterior (x X y Y : K) (hx : x*X=1) (hy : y*Y=1) :
    e 3 [1,1,x,X,y,Y] = 2*(1 + (1+x+X)*(1+y+Y)) := by
  simp only [e]
  linear_combination (2+y+Y)*hx + (2+x+X)*hy

end QV.Sixfold
