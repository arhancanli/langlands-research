import PureCorner
import PureSupport

/-! The finite-order action of a corner containing the invariant operators
    rules out a finite-dimensional subspace supported at a point. -/
noncomputable section
namespace QV.Pure
open Module

variable {k A V ι : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [Fintype ι]
    {S : Set (End k V)} {ρ : A →ₗ[k] End k V}
    {e : A} {r : ι → A} {d x : A}

def finiteOrder (S : Set (End k V)) (ρ : A →ₗ[k] End k V) :=
  ∀ a, ∃ n, hasOrder S n (ρ a)

theorem stable (h : finiteOrder S ρ) (a : A) (v : V) (hv : v ∈ pointSpace S) :
    ρ a v ∈ pointSpace S := by
  obtain ⟨n,hn⟩ := h a
  exact point_stable hn hv

def restrictAction (h : finiteOrder S ρ) : A →ₗ[k] End k (pointSpace S) where
  toFun a := (ρ a).restrict (stable h a)
  map_add' := by
    intro a b
    ext v
    change ρ (a+b) v.val = ρ a v.val + ρ b v.val
    rw [map_add,LinearMap.add_apply]
  map_smul' := by
    intro c a
    ext v
    change ρ (c • a) v.val = c • ρ a v.val
    rw [map_smul,LinearMap.smul_apply]

theorem restricted_one (h : finiteOrder S ρ) (h1 : ρ 1 = 1) :
    restrictAction h 1 = 1 := by
  ext v
  change ρ 1 v.val = v.val
  rw [h1,Module.End.one_apply]

theorem restricted_mul (h : finiteOrder S ρ)
    (hπ : ∀ u v, ρ (u*e*v) = ρ u * ρ v) (u v : A) :
    restrictAction h (u*e*v) = restrictAction h u * restrictAction h v := by
  ext a
  change ρ (u*e*v) a.val = ρ u (ρ v a.val)
  rw [hπ, Module.End.mul_apply]

variable [CharZero k]

theorem corner_vanishing [FiniteDimensional k (pointSpace S)]
    (h : finiteOrder S ρ) (h1 : ρ 1 = 1)
    (hπ : ∀ u v, ρ (u*e*v) = ρ u * ρ v)
    (hg : generators e r) (hw : d*x-x*d=1) :
    pointSpace S = ⊥ := by
  by_contra hn
  have : Nontrivial (pointSpace S) := Submodule.nontrivial_iff_ne_bot.mpr hn
  exact no_corner (restricted_one h h1) (restricted_mul h hπ) hg hw

theorem corner_no_line [FiniteDimensional k (pointSpace S)]
    (h : finiteOrder S ρ) (h1 : ρ 1 = 1)
    (hπ : ∀ u v, ρ (u*e*v) = ρ u * ρ v)
    (hg : generators e r) (hw : d*x-x*d=1)
    {v : V} (hv : ∀ a ∈ S, a v = 0) : v = 0 := by
  have hV : v ∈ pointSpace S :=
    mem_point.mpr ⟨0+1,layer_step.mpr fun a ha => (hv a ha) ▸ Submodule.zero_mem _⟩
  rwa [corner_vanishing h h1 hπ hg hw,Submodule.mem_bot] at hV

end QV.Pure
