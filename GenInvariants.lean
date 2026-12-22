import GenWeyl
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.Ring

/-! Linear forms fixed by the six mirrors and the invariant ring of
simultaneous negation, including passage from squares to every invariant. -/
namespace QV.Generation
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def axis (i : Fin 6) : ℚ × ℚ :=
  match i with
  | 0 => (1,0)
  | 1 => (0,1)
  | 2 => (1,1)
  | 3 => (1,2)
  | 4 => (2,1)
  | 5 => (1,-1)

def along (i : Fin 6) (p : V × V) : V :=
  (axis i).1 • p.1 + (axis i).2 • p.2

theorem axis_fixed (i : Fin 6) (p : V × V) :
    along i (mirror i p) = along i p := by
  rcases p with ⟨x,y⟩
  fin_cases i <;> simp [along, axis, mirror] <;> module

theorem independent_axes : ∀ i j, i ≠ j →
    (axis i).1 * (axis j).2 - (axis j).1 * (axis i).2 ≠ 0 := by decide +kernel

theorem cancel_scalar (S : Submodule ℚ V) {a : ℚ} (ha : a ≠ 0) {x : V}
    (hx : a • x ∈ S) : x ∈ S := by
  simpa only [inv_smul_smul₀ ha] using S.smul_mem a⁻¹ hx

theorem axes_generate (i j : Fin 6) (h : i ≠ j) (S : Submodule ℚ V) (p : V × V)
    (hi : along i p ∈ S) (hj : along j p ∈ S) : p.1 ∈ S ∧ p.2 ∈ S := by
  constructor
  · apply cancel_scalar S (independent_axes i j h)
    convert S.sub_mem (S.smul_mem (axis j).2 hi) (S.smul_mem (axis i).2 hj) using 1
    unfold along
    module
  · apply cancel_scalar S (independent_axes i j h)
    convert S.sub_mem (S.smul_mem (axis i).1 hj) (S.smul_mem (axis j).1 hi) using 1
    unfold along
    module

theorem large_axes {A : Type*} [AddCommGroup A] (D : AddSubgroup (A × A))
    {p : D} (hp : high p) (h : ∀ u : D, high u → ∃ i, mirror i u.val = u.val)
    (k : ∀ i, fixedOn D i ≠ ⊤) (S : Submodule ℚ V) (v : V × V)
    (jets : ∀ i, ∀ u : D, justMirror u.val i → along i v ∈ S) :
    v.1 ∈ S ∧ v.2 ∈ S := by
  obtain ⟨i,j,hij,hi,t,hj⟩ := independent_stabilizers D hp h k
  exact axes_generate i j hij S v (jets i p hi) (jets j t hj)

theorem three_axes (S : Submodule ℚ V) (v : V × V)
    (jets : ∀ i, ∀ u : Fin 3 × Fin 3, justMirror u i → along i v ∈ S) :
    v.1 ∈ S ∧ v.2 ∈ S :=
  axes_generate 3 4 (by decide) S v (jets _ _ torsion_three.1)
    (jets _ _ torsion_three.2.1)

variable {B : Type*} [CommRing B] [Algebra ℚ B]

theorem squares_cross (S : Subalgebra ℚ B) {x y : B} (hx : x^2 ∈ S)
    (hy : y^2 ∈ S) (hz : (-x-y)^2 ∈ S) : x*y ∈ S := by
  apply cancel_scalar S.toSubmodule (show (2 : ℚ) ≠ 0 by decide)
  rw [two_smul, show x*y+x*y = (-x-y)^2-x^2-y^2 by ring]
  exact S.sub_mem (S.sub_mem hz hx) hy

/-- A polynomial in x,y can be represented simultaneously at both signs
using an even part and two odd terms with coefficients in S. This does
not assume a priori that S is fixed by the involution. -/
theorem split_sign (S : Subalgebra ℚ B) {x y : B} (hx : x^2 ∈ S)
    (hy : y^2 ∈ S) (hz : (-x-y)^2 ∈ S) (φ : B →ₐ[ℚ] B)
    (px : φ x = -x) (py : φ y = -y) {b : B} (hb : b ∈ Algebra.adjoin ℚ {x,y}) :
    ∃ u v w : S, b = ↑u + ↑v*x + ↑w*y ∧ φ b = ↑u - ↑v*x - ↑w*y := by
  let xx : S := ⟨x^2,hx⟩
  let xy : S := ⟨x*y,squares_cross S hx hy hz⟩
  let yy : S := ⟨y^2,hy⟩
  induction hb using Algebra.adjoin_induction with
  | mem b h =>
    rcases h with rfl | h
    · exact ⟨0,1,0,by simp [px]⟩
    · have e : b = y := h
      subst b
      exact ⟨0,0,1,by simp [py]⟩
  | algebraMap a =>
    exact ⟨algebraMap ℚ S a,0,0,by simp⟩
  | add b c _ _ ha hc =>
    obtain ⟨u,v,w,hb,hpb⟩ := ha
    obtain ⟨r,s,t,hc,hpc⟩ := hc
    refine ⟨u+r,v+s,w+t,?_,?_⟩
    · rw [hb,hc]; simp only [Subalgebra.coe_add]; ring
    · rw [map_add,hpb,hpc]; simp only [Subalgebra.coe_add]; ring
  | mul b c _ _ ha hc =>
    obtain ⟨u,v,w,hb,hpb⟩ := ha
    obtain ⟨r,s,t,hc,hpc⟩ := hc
    refine ⟨u*r+v*s*xx+(v*t+w*s)*xy+w*t*yy,u*s+v*r,u*t+w*r,?_,?_⟩
    · rw [hb,hc]
      simp only [Subalgebra.coe_add,Subalgebra.coe_mul,xx,xy,yy]
      ring
    · rw [map_mul,hpb,hpc]
      simp only [Subalgebra.coe_add,Subalgebra.coe_mul,xx,xy,yy]
      ring

theorem even_ring (S : Subalgebra ℚ B) {x y : B} (hx : x^2 ∈ S)
    (hy : y^2 ∈ S) (hz : (-x-y)^2 ∈ S) (φ : B →ₐ[ℚ] B)
    (px : φ x = -x) (py : φ y = -y) {b : B} (hb : b ∈ Algebra.adjoin ℚ {x,y})
    (fixed : φ b = b) : b ∈ S := by
  obtain ⟨u,v,w,h,h'⟩ := split_sign S hx hy hz φ px py hb
  apply cancel_scalar S.toSubmodule (show (2 : ℚ) ≠ 0 by decide)
  rw [two_smul, show b+b = (u : B)+u by linear_combination h + h' - fixed]
  exact S.add_mem u.property u.property

end QV.Generation
