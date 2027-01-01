import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace QV.Paired
open Module

variable {k A B C : Type*} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]

theorem padded_surjection [FiniteDimensional k A] [FiniteDimensional k B]
    (h : finrank k B ≤ finrank k A) :
    ∃ f : A →ₗ[k] B, Function.Surjective f := by
  let D := Fin (finrank k A - finrank k B) → k
  let e : A ≃ₗ[k] (B × D) := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_prod, show finrank k D = finrank k A - finrank k B by
      simp [D]]
    exact (Nat.add_sub_of_le h).symm)
  refine ⟨(LinearMap.fst k B D).comp e.toLinearMap, fun b => ⟨e.symm (b,0), ?_⟩⟩
  simp

/-- Split off the kernel of a quotient, retaining the given quotient map. -/
theorem split_quotient (f : A →ₗ[k] B) (hf : Function.Surjective f) :
    ∃ e : A ≃ₗ[k] B × LinearMap.ker f, ∀ a, (e a).1 = f a := by
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have sec_b (b : B) : f (s b) = b := DFunLike.congr_fun hs b
  let e : A ≃ₗ[k] B × LinearMap.ker f :=
    { toFun := fun a => (f a, ⟨a - s (f a), by simp [LinearMap.mem_ker,sec_b]⟩)
      invFun := fun x => x.2.val + s x.1
      map_add' := by intros; ext <;> simp [add_sub_add_comm]
      map_smul' := by intros; ext <;> simp [smul_sub]
      left_inv := by intro a; simp
      right_inv := by
        rintro ⟨b,⟨a,ha⟩⟩
        rw [LinearMap.mem_ker] at ha
        ext <;> simp [ha,sec_b] }
  exact ⟨e,fun _ => rfl⟩

/-- A fixed presentation on the augmented cotangent space can be
lifted surjectively at every auxiliary level within the same bound. -/
theorem lift_generators [FiniteDimensional k A] [FiniteDimensional k B]
    [FiniteDimensional k C] (f : B →ₗ[k] C) (g : A →ₗ[k] C)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : finrank k B ≤ finrank k A) :
    ∃ l : A →ₗ[k] B, Function.Surjective l ∧ f.comp l = g := by
  obtain ⟨e,he⟩ := split_quotient f hf
  obtain ⟨d,hd⟩ := split_quotient g hg
  have le : finrank k (LinearMap.ker f) ≤ finrank k (LinearMap.ker g) := by
    rw [e.finrank_eq, d.finrank_eq, finrank_prod, finrank_prod] at h
    exact Nat.le_of_add_le_add_left h
  obtain ⟨u,hu⟩ := padded_surjection le
  let m : C × LinearMap.ker g →ₗ[k] C × LinearMap.ker f :=
    LinearMap.prodMap LinearMap.id u
  let l := e.symm.toLinearMap.comp (m.comp d.toLinearMap)
  refine ⟨l, ?_, ?_⟩
  · intro b
    obtain ⟨a,ha⟩ := hu (e b).2
    refine ⟨d.symm ((e b).1,a), ?_⟩
    apply e.injective
    simp [l,m,ha]
  · ext a
    rw [LinearMap.comp_apply, ← he]
    simp [l,m,hd]

end QV.Paired
