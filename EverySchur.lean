import Mathlib.RepresentationTheory.Irreducible

noncomputable section
namespace QV.Every

open Representation

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Nontrivial V] [FiniteDimensional K V] [IsAlgClosed K]

def onSubgroup (ρ : Representation K G V) (H : Subgroup G) :
    Representation K H V := ρ.comp H.subtype

variable (ρ σ : Representation K G V) (H : Subgroup G)

omit [Nontrivial V] in
theorem scalar_on_kernel [IsIrreducible (onSubgroup ρ H)] (f : Module.End K V)
    (hf : ∀ h, h ∈ H → f * ρ h = ρ h * f) : ∃ c : K, f = c • 1 := by
  let T : IntertwiningMap (onSubgroup ρ H) (onSubgroup ρ H) :=
    ⟨f, fun h => hf h h.property⟩
  obtain ⟨c,h⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 T
  exact ⟨c, congrArg IntertwiningMap.toLinearMap h.symm⟩

omit [Nontrivial V] [FiniteDimensional K V] [IsAlgClosed K] in
theorem ratio_centralizes [H.Normal]
    (h : ∀ m, m ∈ H → ρ m = σ m) (g k : G) (hk : k ∈ H) :
    σ g * ρ g⁻¹ * ρ k = ρ k * (σ g * ρ g⁻¹) := by
  have hh := h (g⁻¹*k*g) (by
    simpa only [inv_inv] using Subgroup.Normal.conj_mem (inferInstance : H.Normal) k hk g⁻¹)
  calc
    _ = σ g * (ρ (g⁻¹*k*g) * ρ g⁻¹) := by simp [← map_mul, mul_assoc]
    _ = σ g * (σ (g⁻¹*k*g) * ρ g⁻¹) := by rw [hh]
    _ = _ := by rw [← mul_assoc, ← map_mul]; simp [h k hk, mul_assoc]

omit [Nontrivial V] in
theorem twist_scalar [H.Normal] [IsIrreducible (onSubgroup ρ H)]
    (h : ∀ m, m ∈ H → ρ m = σ m) (g : G) :
    ∃ c : K, σ g = c • ρ g := by
  obtain ⟨c,hc⟩ := scalar_on_kernel ρ H _ (ratio_centralizes ρ σ H h g)
  refine ⟨c, ?_⟩
  have ht := congrArg (fun T : Module.End K V => T * ρ g) hc
  simpa [mul_assoc, ← map_mul, smul_mul_assoc] using ht

omit [FiniteDimensional K V] [IsAlgClosed K] in
theorem scalar_unique (g : G) (c d : K) (h : c • ρ g = d • ρ g) : c = d := by
  have h0 : ρ g ≠ 0 := by
    intro hz
    have hh : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [hz,zero_mul] at hh
    exact zero_ne_one hh
  exact smul_left_injective K h0 h

theorem relative_character [H.Normal] [IsIrreducible (onSubgroup ρ H)]
    (h : ∀ m, m ∈ H → ρ m = σ m) :
    ∃ x : G →* K, (∀ g, σ g = x g • ρ g) ∧ ∀ g, g ∈ H → x g = 1 := by
  choose x hx using twist_scalar ρ σ H h
  have triv : ∀ g, g ∈ H → x g = 1 := by
    intro g hg
    apply scalar_unique ρ g
    rw [← hx, one_smul, h g hg]
  have hmul : ∀ a b, x (a*b) = x a * x b := by
    intro a b
    apply scalar_unique ρ (a*b)
    rw [← hx, map_mul, hx a, hx b, map_mul, smul_mul_assoc, mul_smul_comm, mul_smul]
  exact ⟨⟨⟨x,triv 1 H.one_mem⟩,hmul⟩,hx,triv⟩

end QV.Every
