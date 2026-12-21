import RecoveryFixed
import Mathlib.RepresentationTheory.Maschke
import Mathlib.LinearAlgebra.Projection

/-! Splitting off the part detected by a nonzero intertwiner. -/
noncomputable section
open Representation
namespace QV.Recovery
variable {G : Type*} [Group G] {V W P Q : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {π : Representation ℂ G P} {θ : Representation ℂ G Q}

def join (e : ρ.Equiv σ) (d : π.Equiv θ) : (ρ.prod π).Equiv (σ.prod θ) :=
  Representation.Equiv.mk (e.toLinearEquiv.prodCongr d.toLinearEquiv) (by
    intro g
    apply LinearMap.ext
    rintro ⟨x,y⟩
    exact Prod.ext (e.toIntertwiningMap.isIntertwining _ _ g x) (d.toIntertwiningMap.isIntertwining _ _ g y))

theorem sub_compl {S T : Subrepresentation ρ} (h : IsCompl S T) :
    IsCompl S.toSubmodule T.toSubmodule := by
  constructor
  · rw [disjoint_iff]
    exact congrArg Subrepresentation.toSubmodule h.inf_eq_bot
  · rw [codisjoint_iff]
    exact congrArg Subrepresentation.toSubmodule h.sup_eq_top

def splitEquiv {S T : Subrepresentation ρ} (h : IsCompl S T) :
    (S.toRepresentation.prod T.toRepresentation).Equiv ρ :=
  Representation.Equiv.mk (Submodule.prodEquivOfIsCompl _ _ (sub_compl h)) (by
    intro g
    apply LinearMap.ext
    rintro ⟨x,y⟩
    exact (map_add (ρ g) (x:V) (y:V)).symm)

def throughRange (f : IntertwiningMap ρ σ) (T : Subrepresentation ρ) :
    IntertwiningMap T.toRepresentation f.range.toRepresentation where
  toLinearMap := f.toLinearMap.rangeRestrict.comp T.toSubmodule.subtype
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (f.isIntertwining _ _ g x)

theorem range_bij (f : IntertwiningMap ρ σ) {T : Subrepresentation ρ}
    (h : IsCompl T f.ker) : Function.Bijective (throughRange f T) := by
  have hs := sub_compl h
  constructor
  · intro x y hxy
    have hz : (x:V) - y ∈ f.ker.toSubmodule := by
      change f.toLinearMap ((x:V)-y) = 0
      rw [map_sub,sub_eq_zero]
      exact congrArg Subtype.val hxy
    exact Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp hs.disjoint _
      (T.toSubmodule.sub_mem x.property y.property) hz))
  · rintro ⟨w,⟨x,rfl⟩⟩
    have hx : x ∈ T.toSubmodule ⊔ f.ker.toSubmodule := by rw [hs.sup_eq_top]; trivial
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨y,hy⟩,Subtype.ext ?_⟩
    change f.toLinearMap y = f.toLinearMap (y+z)
    change f.toLinearMap z = 0 at hz
    rw [map_add,hz,add_zero]

def ontoRange (f : IntertwiningMap ρ σ) {T : Subrepresentation ρ}
    (h : IsCompl T f.ker) : T.toRepresentation.Equiv f.range.toRepresentation :=
  (throughRange f T).ofBijective (range_bij f h)

theorem split_character [FiniteDimensional ℂ V] {S T : Subrepresentation ρ} (h : IsCompl S T) :
    S.toRepresentation.character + T.toRepresentation.character = ρ.character := by
  rw [← Representation.char_iso (splitEquiv h)]
  funext g
  exact (LinearMap.trace_prodMap' (S.toRepresentation g) (T.toRepresentation g)).symm

theorem residual [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (h : ρ.character = σ.character)
    (f : IntertwiningMap ρ σ) {T : Subrepresentation ρ} {U : Subrepresentation σ}
    (ht : IsCompl T f.ker) (hu : IsCompl f.range U) :
    f.ker.toRepresentation.character = U.toRepresentation.character := by
  have e := Representation.char_iso (ontoRange f ht)
  have eq := split_character ht
  rw [e,h,← split_character hu] at eq
  exact add_left_cancel eq

end QV.Recovery
