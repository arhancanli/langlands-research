import Mathlib.LinearAlgebra.Isomorphisms

/-! The outside quotient survives taking all translates by a commuting
action. The algebra R is allowed to be noncommutative. No length bound
is imposed on the family of kernel pieces or their sum. -/
noncomputable section
open Submodule LinearMap
namespace QV.Flags

variable {R X P ι : Type*} [Ring R] [AddCommGroup X] [Module R X]
    [AddCommGroup P] [Module R P]

def protects (R : Type*) [Ring R] {X P : Type*} [AddCommGroup X] [Module R X]
    [AddCommGroup P] [Module R P] (x : X) (y : P) : Prop :=
  ∃ r : R, r • x = 0 ∧ r • y ≠ 0

def excludes (P : Type*) [AddCommGroup P] [Module R P] (M : Submodule R X) : Prop :=
  ∀ x ∈ M, ∀ y : P, y ≠ 0 → protects R x y

def times (R : Type*) [Ring R] {X : Type*} [AddCommGroup X] [Module R X]
    (x : X) : R →ₗ[R] X where
  toFun r := r • x
  map_add' _ _ := add_smul _ _ _
  map_smul' _ _ := mul_smul _ _ _

theorem excludes_iff (M : Submodule R X) : excludes P M ↔
    ∀ N : Submodule R X, N ≤ M → ∀ f : N →ₗ[R] P, f = 0 := by
  constructor
  · intro h N hN f
    ext x
    change f x = 0
    by_contra hn
    obtain ⟨r,hx,hr⟩ := h x (hN x.property) _ hn
    have h0 : r • x = 0 := Subtype.ext hx
    exact hr (by rw [← map_smul,h0,map_zero])
  · intro h x hx y hy
    by_contra hno
    let u := times R x
    let v := times R y
    have hu : u.range ≤ M := by
      rintro _ ⟨r,rfl⟩
      exact M.smul_mem r hx
    have hk : ker u.rangeRestrict ≤ ker v := by
      intro r hr
      apply mem_ker.mpr
      by_contra hv
      have hr' := congrArg Subtype.val (mem_ker.mp hr)
      exact hno ⟨r,hr',hv⟩
    have he := LinearMap.equivOfSurjective_apply
      (f := u.rangeRestrict) u.surjective_rangeRestrict hk (m := 1)
    rw [h _ hu (u.rangeRestrict.liftOfSurjective u.surjective_rangeRestrict ⟨v,hk⟩)] at he
    exact hy ((one_smul R y).symm.trans he.symm)

theorem excludes_sum (M : ι → Submodule R X) (h : ∀ i, excludes P (M i)) :
    excludes P (⨆ i, M i) := by
  intro x hx
  have step : ∀ r : R, ∀ y : P, y ≠ 0 → protects R (r • x) y := by
    refine Submodule.iSup_induction M
      (motive := fun x => ∀ r : R, ∀ y : P, y ≠ 0 → protects R (r • x) y) hx ?_ ?_ ?_
    · intro i a ha r y hy
      exact h i (r • a) ((M i).smul_mem r ha) y hy
    · intro r y hy
      exact ⟨1,by simp,by simpa using hy⟩
    · intro a b ha hb r y hy
      obtain ⟨s,hs,hs'⟩ := hb r y hy
      obtain ⟨t,ht,ht'⟩ := ha (s*r) (s • y) hs'
      refine ⟨t*s,?_,by rwa [mul_smul]⟩
      rw [smul_add,mul_smul,smul_add,hs,add_zero,← mul_smul s,ht]
  simpa only [one_smul] using step 1

variable {Z : Type*} [AddCommGroup Z] [Module R Z]

theorem excludes_image (M : Submodule R X) (h : excludes P M) (b : X →ₗ[R] Z) :
    excludes P (M.map b) := by
  rintro _ ⟨x,hx,rfl⟩ y hy
  obtain ⟨r,hr,he⟩ := h x hx y hy
  exact ⟨r,by rw [← map_smul,hr,map_zero],he⟩

theorem survives_translates {U : Submodule R X} (q : U →ₗ[R] P)
    (h : excludes P q.ker) (b : ι → (X →ₗ[R] X)) (e : ι) (he : b e = LinearMap.id) :
    (⨆ i, (q.ker.map U.subtype).map (b i)).comap U.subtype = q.ker := by
  let K := fun i => (q.ker.map U.subtype).map (b i)
  have hK : excludes P (⨆ i, K i) := excludes_sum K fun i =>
    excludes_image _ (excludes_image _ h U.subtype) (b i)
  apply le_antisymm
  · intro x hx
    apply mem_ker.mpr
    by_contra hy
    obtain ⟨r,hr,hr'⟩ := hK x hx (q x) hy
    exact hr' (by rw [← map_smul,show r • x = 0 from Subtype.ext hr,map_zero])
  · intro x hx
    apply Submodule.mem_iSup_of_mem e
    rw [he]
    exact ⟨x.val,⟨x,hx,rfl⟩,rfl⟩

end QV.Flags
