import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Restricted

/- A Cech chart for the coadjoint bundle of a nonsplit extension on
an elliptic curve in characteristic two. Representatives (t,v,w) are
matrices with second diagonal entry zero, modulo scalar matrices. -/
variable {k : Type*} [Field k] [CharP k 2]

private theorem dbl (a : k) : a+a=0 := by
  have h : (2 : k) = 0 := CharP.cast_eq_zero k 2
  rw [← two_mul, h, zero_mul]

def move (a : k) (t v w : k) := v + a*t + a^2*w

theorem compose_move (a b t v w : k) :
    move a t (move b t v w) w = move (a+b) t v w := by
  have h : (a+b)^2 = a^2 + b^2 := by
    rw [add_sq, show (2 : k) = 0 from CharP.cast_eq_zero k 2]
    ring
  unfold move
  rw [h]
  ring

theorem quotient_conjugation (a t v w : k) :
    (t+a*w-(w*a) = t) ∧ (v-(t+a*w)*a = move a t v w) := by
  constructor
  · ring
  · rw [sub_eq_add_neg, show -((t+a*w)*a) = (t+a*w)*a from
        neg_eq_of_add_eq_zero_left (dbl _)]
    unfold move
    ring

omit [CharP k 2] in
theorem conjugacy_scalar (a d b u : k) (hu : u ≠ 0) :
    (u*b=0 ∧ a*u=u*d) ↔ b=0 ∧ a=d := by
  rw [mul_eq_zero, or_iff_right hu, mul_comm u d, mul_left_inj' hu]

theorem square_root_one {a : k} (h : a^2=1) : a = 1 := by
  have hs : (a+1)^2 = 0 := by
    rw [add_sq, h, show (2 : k) = 0 from CharP.cast_eq_zero k 2]
    simpa using dbl (1 : k)
  have ha := eq_zero_of_pow_eq_zero hs
  exact add_right_cancel (ha.trans (dbl (1 : k)).symm)

section Cech
omit [CharP k 2]
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable (D : V →ₗ[k] W) (e fe : W)

/-- Only the off-diagonal entry v needs to be glued. -/
def glue (t w : k) (v : V) := D v = t • e + w • fe

theorem obstruction {t w c : k} {q : V} (F : fe = c • e + D q)
    (nonsplit : e ∉ LinearMap.range D) :
    (∃ v, glue D e fe t w v) ↔ t+w*c=0 := by
  have eq : t • e + w • fe = (t+w*c) • e + D (w • q) := by
    rw [F, map_smul, smul_add, ← mul_smul, ← add_assoc, ← add_smul]
  unfold glue
  rw [eq]
  constructor
  · rintro ⟨v,hv⟩
    by_contra hn
    apply nonsplit
    refine ⟨(t+w*c)⁻¹ • (v-w • q), ?_⟩
    rw [map_smul, map_sub, hv, add_sub_cancel_right, inv_smul_smul₀ hn]
  · intro h
    exact ⟨w • q, by rw [h, zero_smul, zero_add]⟩

theorem nilpotent_solutions {w c : k} {q : V} (F : fe = c • e + D q)
    (nonsplit : e ∉ LinearMap.range D) :
    (∃ v, glue D e fe 0 w v) ↔ w=0 ∨ c=0 := by
  rw [obstruction D e fe F nonsplit, zero_add, mul_eq_zero]

theorem jump {c : k} {q : V} (F : fe = c • e + D q)
    (nonsplit : e ∉ LinearMap.range D) :
    (∃ w : k, w ≠ 0 ∧ ∃ v, glue D e fe 0 w v) ↔ c=0 := by
  simp only [nilpotent_solutions D e fe F nonsplit]
  constructor
  · rintro ⟨w, hw, h⟩
    exact h.resolve_left hw
  · exact fun h => ⟨1, one_ne_zero, Or.inr h⟩

theorem solution_coset {v : V} {t w : k} (x : glue D e fe t w v) (u : V) :
    glue D e fe t w u ↔ u-v ∈ LinearMap.ker D := by
  unfold glue at *
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, x]
end Cech

end QV.Restricted
