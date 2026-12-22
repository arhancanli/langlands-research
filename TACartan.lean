import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.End

/-! Control of all twists fixing a principal level. No assumption that
the image of the central torus is open in the determinant quotient. -/
noncomputable section
namespace QV.TypeA
open Subgroup LinearMap
variable {G D : Type*} [Group G] [CommGroup D] (p : G →* D)
    (K : Subgroup G)

def cartan : Prop :=
  ∀ g : G, ∃ a b t : G, a ∈ normalizer K ∧ b ∈ normalizer K ∧ g = a*t*b ∧
    ∀ u ∈ K.map p, ∃ k ∈ K, p k = u ∧ k*t = t*k

theorem conjugate_image (a k : G) : p (a*k*a⁻¹) = p k := by
  rw [map_mul,map_mul,map_inv,mul_comm (p a),mul_assoc,mul_inv_cancel,mul_one]

variable {p K}
theorem cartan_intersection (hc : cartan p K) (g : G) {u : D} (hu : u ∈ K.map p) :
    ∃ l ∈ K, ∃ r ∈ K, p l = u ∧ p r = u ∧ l*g = g*r := by
  obtain ⟨a,b,t,ha,hb,rfl,ht⟩ := hc g
  obtain ⟨k,hk,hp,he⟩ := ht u hu
  refine ⟨a*k*a⁻¹,(mem_normalizer_iff.mp ha k).mp hk,
    b⁻¹*k*b,(mem_normalizer_iff''.mp hb k).mp hk, (conjugate_image p _ _).trans hp,?_,?_⟩
  · simpa using (conjugate_image p b⁻¹ k).trans hp
  · simp only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left]
    rw [← mul_assoc k,he,mul_assoc]

theorem cartan_character (hc : cartan p K) {f : G → ℂ} {χ ψ : D →* ℂ}
    (hl : ∀ k ∈ K, ∀ g, f (k*g) = χ (p k) * f g)
    (hr : ∀ k ∈ K, ∀ g, f (g*k) = ψ (p k) * f g)
    (hf : ∃ g, f g ≠ 0) {u : D} (hu : u ∈ K.map p) : χ u = ψ u := by
  obtain ⟨g,hg⟩ := hf
  obtain ⟨l,hl',r,hr',he,he',ht⟩ := cartan_intersection hc g hu
  apply mul_right_cancel₀ hg
  rw [← he,← hl _ hl',ht,hr _ hr',he',he]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : G →* Module.End ℂ V}

theorem cyclic_coefficient {v : V} {w : V →ₗ[ℂ] ℂ} (hw : w ≠ 0)
    (hv : Submodule.span ℂ (Set.range fun g => ρ g v) = ⊤) :
    ∃ g, w (ρ g v) ≠ 0 := by
  by_contra h
  have hker : Submodule.span ℂ (Set.range fun g => ρ g v) ≤ ker w := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g,rfl⟩
    exact mem_ker.mpr (not_ne_iff.mp (fun hh => h ⟨g,hh⟩))
  rw [hv,top_le_iff,LinearMap.ker_eq_top] at hker
  exact hw hker

theorem principal_character_unique (hc : cartan p K) {v : V} {w : V →ₗ[ℂ] ℂ}
    {χ ψ : D →* ℂ} (hw : w ≠ 0)
    (hv : Submodule.span ℂ (Set.range fun g => ρ g v) = ⊤)
    (hl : ∀ k ∈ K, ∀ x, w (ρ k x) = χ (p k) * w x)
    (hr : ∀ k ∈ K, ρ k v = ψ (p k) • v)
    {u : D} (hu : u ∈ K.map p) : χ u = ψ u := by
  refine cartan_character (f := fun g => w (ρ g v)) hc ?_ ?_ (cyclic_coefficient hw hv) hu
  · intro k hk g
    rw [map_mul,Module.End.mul_apply,hl k hk]
  · intro k hk g
    rw [map_mul,Module.End.mul_apply,hr k hk,map_smul,map_smul,smul_eq_mul]

end QV.TypeA
