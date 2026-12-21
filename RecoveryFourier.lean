import RecoveryCoset
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Detection of class functions on all abelian-by-nilpotent groups
from the linear characters on subnormal subgroups. -/
noncomputable section
open Finset
namespace QV.Recovery

theorem fibre_test {X : Type*} [Fintype X] {D : Type*} [AddCommGroup D] [Finite D]
    (π : X → D) (f : X → ℂ) (g : X)
    (hc : ∀ x, π x = π g → f x = f g)
    (ht : ∀ ψ : AddChar D ℂ, ∑ x, f x * ψ (π x) = 0) : f g = 0 := by
  classical
  let := Fintype.ofFinite D
  have H : ∑ x, f x * (∑ ψ : AddChar D ℂ, ψ (π x - π g)) = 0 := by
    simp_rw [mul_sum, AddChar.map_sub_eq_div, ← mul_div_assoc]
    rw [sum_comm]
    exact sum_eq_zero fun ψ _ => by rw [← sum_div,ht,zero_div]
  simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero,mul_ite,mul_zero] at H
  rw [← sum_filter] at H
  let T := univ.filter (fun x => π x = π g)
  have hm : g ∈ T := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have E : (∑ x ∈ T, f x * (Fintype.card D : ℂ)) = ∑ _ ∈ T, f g * (Fintype.card D : ℂ) :=
    sum_congr rfl fun x hx => by rw [hc _ (mem_filter.mp hx).2]
  rw [E,sum_const,nsmul_eq_mul] at H
  have hp : (T.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ⟨g,hm⟩).ne'
  have hd : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hp)).resolve_right hd

variable {G : Type*} [Group G]

def isClass (f : G → ℂ) := ∀ a x, f (a*x*a⁻¹) = f x

def linearTest [Fintype G] (f : G → ℂ) :=
  ∀ ψ : AddChar (Additive (Abelianization G)) ℂ,
    ∑ x, f x * ψ (Additive.ofMul (Abelianization.of x)) = 0

theorem recover_one [Fintype G] (A : Subgroup G) [A.Normal]
    (hc : ∀ a ∈ A, ∀ b ∈ A, Commute a b) (g : G) (hs : SplitsAt A g)
    (f : G → ℂ) (hf : isClass f) (ht : linearTest f) : f g = 0 := by
  have hsur : Function.Surjective (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk'_surjective (_root_.commutator G)
  let : Finite (Abelianization G) := Finite.of_surjective _ hsur
  refine fibre_test (fun x : G => Additive.ofMul (Abelianization.of x)) f g ?_ ht
  intro x hx
  obtain ⟨a,ha⟩ := fibre A g hc hs (Additive.ofMul.injective hx)
  rw [ha, hf a g]

variable {D : Type*} [Group D] (π : G →* D) (g : G)

def cyclicPart := (Subgroup.zpowers (π g)).comap π

theorem cyclic_mem : g ∈ cyclicPart π g := Subgroup.mem_zpowers _

theorem cyclic_subnormal [Finite D] [Group.IsNilpotent D] :
    (cyclicPart π g).IsSubnormal := (subnormal_all _).comap π

theorem cyclic_split :
    SplitsAt (π.comp (cyclicPart π g).subtype).ker (⟨g,cyclic_mem π g⟩ : cyclicPart π g) := by
  intro x
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (show π (x:G) ∈ Subgroup.zpowers (π g) from x.property)
  let h : cyclicPart π g := ⟨g,cyclic_mem π g⟩
  refine ⟨x*(h^n)⁻¹, ?_, n, (inv_mul_cancel_right _ _).symm⟩
  simp only [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, MonoidHom.comp_apply,
    Subgroup.subtype_apply]
  change π (x:G) * ((π g)^n)⁻¹ = 1
  rw [hn,mul_inv_cancel]

theorem recover_all [Finite G] [Finite D] [Group.IsNilpotent D]
    (hc : ∀ x ∈ π.ker, ∀ y ∈ π.ker, Commute x y)
    (f : G → ℂ) (hf : isClass f)
    (ht : ∀ H : Subgroup G, H.IsSubnormal → ∀ [Fintype H], linearTest fun x : H => f x)
    (g : G) : f g = 0 := by
  let H := cyclicPart π g
  let := Fintype.ofFinite H
  refine recover_one (π.comp H.subtype).ker ?_ ⟨g,cyclic_mem π g⟩ (cyclic_split π g)
    (fun x : H => f x) ?_ (ht H (cyclic_subnormal π g))
  · intro x hx y hy
    exact Subtype.ext (hc x hx y hy).eq
  · exact fun a x => hf a x

theorem abelian_by_nilpotent [Finite G] (A : Subgroup G) [A.Normal]
    [Group.IsNilpotent (G ⧸ A)] (hc : ∀ x ∈ A, ∀ y ∈ A, Commute x y)
    (f : G → ℂ) (hf : isClass f)
    (ht : ∀ H : Subgroup G, H.IsSubnormal → ∀ [Fintype H], linearTest fun x : H => f x) :
    f = 0 := by
  ext g
  exact recover_all (QuotientGroup.mk' A) (by rwa [QuotientGroup.ker_mk']) f hf ht g

end QV.Recovery
