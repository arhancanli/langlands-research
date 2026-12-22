import SASelect
import TASimple

/-! Pointwise scalar selection with a specified simple subquotient.
Only the commuting action is assumed. -/
noncomputable section
open Module LinearMap
namespace QV.Simul

variable {K D M V : Type*} [Field K] [IsAlgClosed K] [Ring D]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [AddCommGroup V] [Module D V]
  {ρ : D →+* Module.End K M} {Z : Set (Module.End K M)}

theorem scalar_minimal {S : Submodule K M}
    (hh : present ρ Z S V) (hmin : ∀ T < S, ¬ present ρ Z T V)
    {b : Module.End K M} (hb : b ∈ Z)
    (hd : ∀ d x, b (ρ d x) = ρ d (b x))
    (hz : ∀ z ∈ Z, ∀ x, b (z x) = z (b x)) :
    ∃ a : K, ∀ x ∈ S, b x = a • x := by
  let _ : Nontrivial S := present_nontrivial hh
  let u : Module.End K S := b.restrict (hh.2.1 b hb)
  obtain ⟨a,ha⟩ := u.exists_eigenvalue
  obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
  have he : b x = a • (x : M) := congrArg Subtype.val hx.apply_eq_smul
  have hne : (x : M) ≠ 0 := fun h => hx.2 (Subtype.ext h)
  let p := b - a • (1 : Module.End K M)
  have hp (y : M) : p y = b y - a • y := by simp [p]
  have hs : ∀ y ∈ S, p y ∈ S := by
    intro y hy
    rw [hp]
    exact S.sub_mem (hh.2.1 b hb _ hy) (S.smul_mem a hy)
  have hlt := proper_image p hs x.property hne (by rw [hp,he,sub_self])
  have hk : present ρ Z (S ⊓ ker p) V := by
    refine (either_piece hh p ?_ ?_).resolve_left (hmin _ hlt)
    · intro d y
      simp only [hp,hd,map_sub,map_smul]
    · intro z h y
      simp only [hp,hz z h,map_sub,map_smul]
  have hle : S ≤ S ⊓ ker p := by
    by_contra h
    exact hmin _ (lt_of_le_not_ge inf_le_left h) hk
  refine ⟨a,fun y hy => ?_⟩
  have h := mem_ker.mp (hle hy).2
  rw [hp,sub_eq_zero] at h
  exact h

theorem select_joint_scalar
    (hh : present ρ Z ⊤ V)
    (hd : ∀ b ∈ Z, ∀ d x, b (ρ d x) = ρ d (b x))
    (hz : ∀ b ∈ Z, ∀ z ∈ Z, ∀ x, b (z x) = z (b x)) :
    ∃ S, present ρ Z S V ∧ ∀ b ∈ Z, ∃ a : K, ∀ x ∈ S, b x = a • x := by
  obtain ⟨S,hS,hmin⟩ := minimal_present hh
  exact ⟨S,hS,fun b hb => scalar_minimal hS hmin hb (hd b hb) (hz b hb)⟩

end QV.Simul
