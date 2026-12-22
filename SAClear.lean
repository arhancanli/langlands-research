import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Group.Submonoid.Membership

/-! Clearing a nullhomotopy after inverting a single shift. The
equations are linear, and the target can have shift torsion. -/
noncomputable section
namespace QV.Simul

variable {R M N M' N' : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    (t : R) (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    [IsLocalizedModule (Submonoid.powers t) f] [IsLocalizedModule (Submonoid.powers t) g]
    (d : M →ₗ[R] N) (d' : M' →ₗ[R] N')
    (h : ∀ m, d' (f m) = g (d m))

include h in
theorem clear_equation {a : N} (ha : ∃ y, d' y = g a) :
    ∃ k : ℕ, ∃ m : M, d m = (t^k) • a := by
  obtain ⟨y,hy⟩ := ha
  obtain ⟨⟨m,s⟩,hs : s • y = f m⟩ :=
    IsLocalizedModule.surj (Submonoid.powers t) f y
  have he : g (d m) = g (s.val • a) := by
    rw [← h,← hs,Submonoid.smul_def,map_smul,hy,map_smul]
  obtain ⟨u,hu⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers t) g).mp he
  obtain ⟨i,hi⟩ := u.property
  obtain ⟨j,hj⟩ := s.property
  dsimp only at hi hj
  refine ⟨i+j,u.val • m,?_⟩
  rw [map_smul,pow_add,hi,hj,mul_smul]
  exact hu

include h in
theorem clear_tail {a : N} (ha : ∃ y, d' y = g a) :
    ∃ k : ℕ, ∀ j ≥ k, (t^j) • a ∈ LinearMap.range d := by
  obtain ⟨k,m,hm⟩ := clear_equation t f g d d' h ha
  refine ⟨k, fun j hj => ⟨(t^(j-k)) • m, ?_⟩⟩
  rw [map_smul,hm,← mul_smul,← pow_add,Nat.sub_add_cancel hj]

include h in
theorem localization_obstruction {a : N}
    (hs : ∀ k : ℕ, ∃ j ≥ k, (t^j) • a ∉ LinearMap.range d) :
    g a ∉ LinearMap.range d' := by
  rintro ⟨y,hy⟩
  obtain ⟨k,hk⟩ := clear_tail t f g d d' h ⟨y,hy⟩
  obtain ⟨j,hj,hbad⟩ := hs k
  exact hbad (hk j hj)

end QV.Simul
