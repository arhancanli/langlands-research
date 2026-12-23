import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.IsSubnormal
import Mathlib.Algebra.Group.Subgroup.Finite

noncomputable section
namespace QV.Angle

open Subgroup

variable {N C : Type*} [CommGroup N] [CommGroup C] (φ : C →* MulAut N)

/-- Multiplicative notation for the operator 1 − h. -/
def diff (h : C) : N →* N where
  toFun x := x / φ h x
  map_one' := by simp
  map_mul' x y := by simp [div_eq_mul_inv]; ac_rfl

def Stable (P : Subgroup N) := ∀ c : C, ∀ x ∈ P, φ c x ∈ P

theorem commutes (c h : C) (x : N) :
    φ c (diff φ h x) = diff φ h (φ c x) := by
  change φ c (x / φ h x) = φ c x / φ h (φ c x)
  rw [map_div]
  have he : φ c * φ h = φ h * φ c := by rw [← map_mul,← map_mul,mul_comm]
  rw [show φ c (φ h x) = φ h (φ c x) from congrArg (fun u : MulAut N => u x) he]

variable (h : C) {P : Subgroup N} (hp : Stable φ P)
include hp

theorem next_le : P.map (diff φ h) ≤ P := by
  rintro _ ⟨x,hx,rfl⟩
  exact P.div_mem hx (hp _ _ hx)

theorem next_stable : Stable φ (P.map (diff φ h)) := by
  rintro c _ ⟨x,hx,rfl⟩
  exact ⟨φ c x,hp _ _ hx,(commutes φ c h x).symm⟩

theorem power_mem (x : N) (hx : x ∈ P) (k : ℕ) :
    x / φ (h^k) x ∈ P.map (diff φ h) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : φ (h^k) x / φ h (φ (h^k) x) ∈ P.map (diff φ h) :=
      ⟨_,hp (h^k) x hx,rfl⟩
    have v := (P.map (diff φ h)).mul_mem ih h1
    rw [div_mul_div_cancel] at v
    rw [pow_succ',map_mul]
    exact v

theorem full_mem (gen : ∀ c : C, ∃ k : ℕ, h^k=c)
    (x : N) (hx : x ∈ P) (c : C) : x / φ c x ∈ P.map (diff φ h) := by
  obtain ⟨k,rfl⟩ := gen c
  exact power_mem φ h hp x hx k

theorem stable_fixed [Finite N] (he : P.map (diff φ h) = P) :
    ∀ x ∈ P, φ h x = x → x = 1 := by
  let f : P → P := fun x => ⟨diff φ h x.val,next_le φ h hp
    (show diff φ h x.val ∈ P.map (diff φ h) from ⟨_,x.property,rfl⟩)⟩
  have hs : Function.Surjective f := by
    intro y
    have hy : y.val ∈ P.map (diff φ h) := he.symm ▸ y.property
    obtain ⟨x,hx,heq⟩ := hy
    exact ⟨⟨x,hx⟩,Subtype.ext heq⟩
  have hinj := Finite.injective_iff_surjective.mpr hs
  intro x hx heq
  have h1 : f ⟨x,hx⟩ = f 1 := by
    apply Subtype.ext
    change x / φ h x = (1 : N) / φ h 1
    rw [heq,div_self',map_one,div_self']
  exact congrArg Subtype.val (hinj h1)

end QV.Angle
