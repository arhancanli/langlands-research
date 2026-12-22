import Mathlib.Algebra.Module.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.Choose

/-!
A normalized family with values in an arbitrary commutative ring.
The result includes Artinian targets and compatibility under specialization.
The denominator can be any element taking the compact module into its
cyclic submodule, provided its value is a unit.
-/
namespace QV.Unramified
variable {R M C D : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [CommRing C] [CommRing D]

def family (y : R →+* C) (v : M) (f : M → C) : Prop :=
  (∀ x z, f (x+z) = f x + f z) ∧
  (∀ (a : R) x, f (a • x) = y a * f x) ∧ f v = 1

def clears (d : R) (v : M) : Prop := ∀ x : M, ∃ a : R, d • x = a • v

theorem family_value {y : R →+* C} {v : M} {f : M → C}
    (hf : family y v f) {d a : R} {x : M} (h : d • x = a • v) :
    y d * f x = y a := by
  rw [← hf.2.1, h, hf.2.1, hf.2.2, mul_one]

theorem unique_family {y : R →+* C} {v : M} {d : R} (hd : clears d v)
    (hdy : IsUnit (y d)) {f g : M → C} (hf : family y v f) (hg : family y v g) :
    f = g := by
  funext x
  obtain ⟨a, ha⟩ := hd x
  exact hdy.mul_left_cancel ((family_value hf ha).trans (family_value hg ha).symm)

theorem cross_multiply {v : M} (hv : Function.Injective (fun a : R => a • v))
    {x : M} {a b c d : R} (ha : d • x = a • v) (hb : c • x = b • v) :
    c * a = d * b := by
  apply hv
  change (c * a) • v = (d * b) • v
  rw [mul_smul, mul_smul, ← ha, ← hb, smul_comm]

theorem lift_family (y : R →+* C) {v : M} (hv : Function.Injective (fun a : R => a • v))
    {d : R} (hd : clears d v) (hdy : IsUnit (y d)) :
    ∃! f, family y v f := by
  classical
  choose r hr using (show ∀ x : M, ∃ a : R, d • x = a • v from hd)
  have hadd : ∀ x z, r (x+z) = r x + r z := by
    intro x z
    apply hv
    change r (x+z) • v = (r x + r z) • v
    rw [add_smul, ← hr, ← hr, ← hr, smul_add]
  have hmul : ∀ (a : R) x, r (a • x) = a * r x := by
    intro a x
    apply hv
    change r (a • x) • v = (a * r x) • v
    rw [mul_smul, ← hr, ← hr, smul_comm]
  have he : r v = d := hv (hr v).symm
  obtain ⟨u, hu⟩ := hdy
  let f := fun x => y (r x) * (↑(u⁻¹) : C)
  have hf : family y v f := by
    refine ⟨?_, ?_, ?_⟩
    · intro x z
      unfold f
      rw [hadd, map_add, add_mul]
    · intro a x
      unfold f
      rw [hmul, map_mul, mul_assoc]
    · unfold f
      rw [he, ← hu, Units.mul_inv]
  exact ⟨f, hf, fun _ hg => unique_family hd ⟨u,hu⟩ hg hf⟩

theorem change_coefficients {y : R →+* C} {v : M} {f : M → C}
    (hf : family y v f) (g : C →+* D) :
    family (g.comp y) v (g ∘ f) := by
  refine ⟨fun x z => ?_, fun a x => ?_, ?_⟩
  · simp only [Function.comp_apply, hf.1, map_add]
  · simp only [Function.comp_apply, hf.2.1, map_mul, RingHom.comp_apply]
  · simp only [Function.comp_apply, hf.2.2, map_one]

end QV.Unramified
