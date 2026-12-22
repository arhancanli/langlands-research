import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.BigOperators.Module

/-! The common twist on sections in the induced model. D is the
determinant character, A the twist on the inducing vector space.
The same computation applies to a tensor of the local cuspidal blocks. -/
noncomputable section
namespace QV.Packets
variable {G P X V : Type*} [Group G] [Group P] [Group X]
  [AddCommGroup V] [Module ℂ V]
  (D : X →* (G →* ℂ)) (A : X →* Module.End ℂ V)

def onSections (i : X) : (G → V) →ₗ[ℂ] (G → V) where
  toFun f g := D i g • A i (f g)
  map_add' f h := by ext; simp [smul_add]
  map_smul' c f := by ext; simp [smul_comm c]

theorem section_apply (i : X) (f : G → V) (g : G) :
    onSections D A i f g = D i g • A i (f g) := rfl

theorem section_one (f : G → V) : onSections D A 1 f = f := by
  funext g
  simp [section_apply]

theorem section_mul (i j : X) (f : G → V) :
    onSections D A (i*j) f = onSections D A i (onSections D A j f) := by
  funext g
  simp [section_apply, map_mul, mul_smul]

def sectionLaw (e : P →* G) (π : P →* Module.End ℂ V) (f : G → V) :=
  ∀ p g, f (e p * g) = π p (f g)

theorem preserve_section (e : P →* G) (π : P →* Module.End ℂ V)
    (i : X) (h : ∀ p v, π p (A i v) = D i (e p) • A i (π p v))
    {f : G → V} (hf : sectionLaw e π f) :
    sectionLaw e π (onSections D A i f) := by
  intro p g
  rw [section_apply, map_mul, hf, section_apply, map_smul, h, mul_comm, mul_smul]

theorem right_covariance (i : X) (f : G → V) (t g : G) :
    onSections D A i f (g*t) =
      D i t • onSections D A i (fun y => f (y*t)) g := by
  rw [section_apply,section_apply,map_mul,mul_comm,mul_smul]

theorem left_translate (i : X) (z : G) (hz : D i z = 1) (f : G → V) :
    (fun g => onSections D A i f (z*g)) =
      onSections D A i (fun g => f (z*g)) := by
  funext g
  simp [section_apply,hz]

theorem finite_sum (i : X) {ι : Type*} (s : Finset ι)
    (z : ι → G) (hz : ∀ j ∈ s, D i (z j) = 1) (f : G → V)
    (ev : V →ₗ[ℂ] ℂ) (he : ∀ v, ev (A i v) = ev v) (g : G) :
    (∑ j ∈ s, ev (onSections D A i f (z j * g))) =
      D i g * ∑ j ∈ s, ev (f (z j * g)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [section_apply,map_mul,hz j hj,one_mul,map_smul,he,smul_eq_mul]

def descends (S : Submodule ℂ (G → V)) :=
  ∀ i, ∀ f ∈ S, onSections D A i f ∈ S

variable {D A} {S : Submodule ℂ (G → V)}
def onQuotient (h : descends D A S) (i : X) :
    ((G → V) ⧸ S) →ₗ[ℂ] ((G → V) ⧸ S) :=
  S.mapQ S (onSections D A i) fun f hf => h i f hf

theorem quotient_apply (h : descends D A S) (i : X) (f : G → V) :
    onQuotient h i (S.mkQ f) = S.mkQ (onSections D A i f) := rfl

theorem quotient_mul (h : descends D A S) (i j : X) (v : (G → V) ⧸ S) :
    onQuotient h (i*j) v = onQuotient h i (onQuotient h j v) := by
  refine Submodule.Quotient.induction_on S v fun f => ?_
  change onQuotient h (i*j) (S.mkQ f) = onQuotient h i (onQuotient h j (S.mkQ f))
  rw [quotient_apply,quotient_apply,quotient_apply,section_mul]

theorem quotient_one (h : descends D A S) (v : (G → V) ⧸ S) :
    onQuotient h 1 v = v := by
  refine Submodule.Quotient.induction_on S v fun f => ?_
  change onQuotient h 1 (S.mkQ f) = S.mkQ f
  rw [quotient_apply,section_one]

theorem quotient_action (h : descends D A S) :
    ∃ B : X →* Module.End ℂ ((G → V) ⧸ S),
      ∀ i f, B i (S.mkQ f) = S.mkQ (onSections D A i f) := by
  exact ⟨{toFun := onQuotient h
          map_one' := LinearMap.ext (quotient_one h)
          map_mul' := fun i j => LinearMap.ext (quotient_mul h i j)}, fun _ _ => rfl⟩

end QV.Packets
