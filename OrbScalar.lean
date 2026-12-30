import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Basic

noncomputable section
namespace QV.OrbitClass

variable {T A : Type*} [Group T] [CommGroup A]

/-- Normalized factor sets of a finite group. -/
structure Factor (T A : Type*) [Group T] [CommGroup A] where
  c : T → T → A
  left : ∀ g, c 1 g = 1
  right : ∀ g, c g 1 = 1
  assoc : ∀ g h u, c g h * c (g*h) u = c g (h*u) * c h u

private theorem cancel_cross (w x y a b t d : A) :
    w * t / (a*b) * (x*y / (t*d)) = w*x*y / (a*b*d) := by
  rw [div_mul_div_comm,show w*t*(x*y) = (w*x*y)*t by ac_rfl,
    show a*b*(t*d) = a*b*d*t by ac_rfl, mul_div_mul_right_eq_div]

def change (a : Factor T A) (b : T → A) (hb : b 1 = 1) : Factor T A where
  c g h := a.c g h * b (g*h) / (b g * b h)
  left g := by simp [hb, a.left]
  right g := by simp [hb, a.right]
  assoc g h u := by
    calc
      _ = a.c g h * a.c (g*h) u * b (g*h*u) / (b g * b h * b u) := by
        exact cancel_cross _ _ _ _ _ _ _
      _ = _ := by
        rw [a.assoc,mul_assoc g, mul_comm (a.c g (h*u)), mul_comm (b g) (b (h*u)),
          mul_comm (a.c g (h*u) * b (g*(h*u)) / (b (h*u)*b g)),cancel_cross]
        congr 1
        ac_rfl

def rowProduct [Fintype T] (a : Factor T A) (g : T) : A := ∏ u, a.c g u

theorem norm_cocycle [Fintype T] (a : Factor T A) (g h : T) :
    a.c g h ^ Fintype.card T * rowProduct a (g*h) =
      rowProduct a g * rowProduct a h := by
  have e := Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
    (f := fun u => a.c g h * a.c (g*h) u) (g := fun u => a.c g (h*u) * a.c h u)
    rfl (fun u _ => a.assoc g h u)
  have e' : (∏ u, a.c g (h*u)) = ∏ u, a.c g u :=
    Equiv.prod_comp (Equiv.mulLeft h) (fun u => a.c g u)
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,e'] at e
  exact e

theorem torsion_change [Fintype T] (a : Factor T A) (b : T → A)
    (hb : b 1 = 1) (hr : ∀ g, b g ^ Fintype.card T = rowProduct a g) (g h : T) :
    (change a b hb).c g h ^ Fintype.card T = 1 := by
  change (a.c g h * b (g*h) / (b g * b h)) ^ Fintype.card T = 1
  rw [div_pow,mul_pow,mul_pow,hr,hr,hr,norm_cocycle,div_self']

theorem torsion_representative [Fintype T] (a : Factor T A)
    (root : ∀ x : A, ∃ y : A, y ^ Fintype.card T = x) :
    ∃ (b : T → A) (hb : b 1 = 1), ∀ g h,
      (change a b hb).c g h ^ Fintype.card T = 1 := by
  classical
  choose r hr using root
  let b (g : T) := if g = 1 then (1 : A) else r (rowProduct a g)
  have hb : b 1 = 1 := by simp [b]
  refine ⟨b,hb,torsion_change a b hb ?_⟩
  intro g
  by_cases he : g = 1
  · simp [he,hb,rowProduct,a.left]
  · simp [b,he,hr]

end QV.OrbitClass
