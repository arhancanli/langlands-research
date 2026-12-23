import EverySchur
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
namespace QV.Every

open Representation

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Nontrivial V] [FiniteDimensional K V] [IsAlgClosed K]

theorem no_self_twist (ρ : Representation K G V) (H : Subgroup G)
    [IsIrreducible (onSubgroup ρ H)]
    (x : G →* K) (hx : ∀ g, g ∈ H → x g = 1)
    (f : Module.End K V) (hf : f ≠ 0)
    (hint : ∀ g, f * ρ g = x g • (ρ g * f)) : ∀ g, x g = 1 := by
  have h : ∀ g, g ∈ H → f * ρ g = ρ g * f := by
    intro g hg
    rw [hint g, hx g hg, one_smul]
  obtain ⟨c,he⟩ := scalar_on_kernel ρ H f h
  have hc : c ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at he
    exact hf he
  intro g
  have h₁ := hint g
  rw [he, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, ← mul_smul] at h₁
  have h₂ := scalar_unique ρ g c (x g*c) h₁
  exact mul_right_cancel₀ hc (h₂.symm.trans (one_mul c).symm)

theorem square_trivial (ρ : Representation K G V) (H : Subgroup G)
    [IsIrreducible (onSubgroup ρ H)]
    (x : G →* K) (hx : ∀ g, g ∈ H → x g = 1)
    (f : Module.End K V) (hf : f ≠ 0)
    (hint : ∀ g, f * ρ g = (x g)^2 • (ρ g * f)) : x^2 = 1 := by
  ext g
  have h := no_self_twist ρ H (x^2) (by
    intro m hm
    simp [hx m hm]) f hf (by intro m; simpa using hint m)
  exact h g

omit [IsAlgClosed K] in
theorem quotient_factor (x : G →* K) (H : Subgroup G) [H.Normal]
    (h : ∀ g, g ∈ H → x g = 1) :
    ∃ χ : (G ⧸ H) →* K, ∀ g, χ (QuotientGroup.mk g) = x g :=
  ⟨QuotientGroup.lift H x (fun g hg => h g hg), fun _ => rfl⟩

end QV.Every
