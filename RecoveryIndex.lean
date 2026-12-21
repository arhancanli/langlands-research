import RecoveryIso
import Mathlib.GroupTheory.Index

/-! Tests of bounded induction degree. The middle kernel need not be cyclic. -/
noncomputable section
open Subgroup Representation
namespace QV.Recovery
variable {G Q N : Type*} [Group G] [Group Q] [Group N]
    (π : G →* Q) (φ : Q →* N) (g : G)

theorem part_le : cyclicPart π g ≤ cyclicPart (φ.comp π) g := by
  intro x hx
  obtain ⟨n,hn⟩ := mem_zpowers_iff.mp (show π x ∈ zpowers (π g) from hx)
  refine mem_comap.mpr (mem_zpowers_iff.mpr ⟨n,?_⟩)
  simp only [MonoidHom.comp_apply,← map_zpow, hn]

theorem image_le :
    (cyclicPart (φ.comp π) g).map π ≤ zpowers (π g) ⊔ φ.ker := by
  rw [← comap_map_eq]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨n,hn⟩ := mem_zpowers_iff.mp (show φ (π x) ∈ zpowers (φ (π g)) from hx)
  exact ⟨π g ^ n,zpow_mem_zpowers _ _,(map_zpow φ (π g) n).trans hn⟩

theorem coset_count [Finite Q] (H K : Subgroup Q) [K.Normal] :
    H.relIndex (H ⊔ K) ≤ Nat.card K := by
  have h1 := relIndex_mul_card H (H ⊔ K)
  rw [inf_of_le_left le_sup_left] at h1
  have h2 := relIndex_mul_card K (H ⊔ K)
  rw [inf_of_le_left le_sup_right, relIndex_sup_right] at h2
  have h3 := Nat.le_of_dvd Nat.card_pos (relIndex_dvd_card K H)
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := H))
  rw [h1, ← h2, Nat.mul_comm (Nat.card K)]
  exact Nat.mul_le_mul_right _ h3

theorem part_index [Finite Q] :
    (cyclicPart π g).relIndex (cyclicPart (φ.comp π) g) ≤ Nat.card φ.ker := by
  unfold cyclicPart
  rw [relIndex_comap]
  exact (relIndex_le_of_le_right (image_le π φ g)
    (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' (relIndex_dvd_card _ _))).trans
    (coset_count (zpowers (π g)) φ.ker)

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

def indexTests (m : ℕ) :=
  ∀ J : Subgroup G, J.IsSubnormal → ∀ H : Subgroup G, H ≤ J → H.relIndex J ≤ m →
    ∀ χ : H →* ℂ, Module.finrank ℂ (twisted ρ H χ).invariants =
      Module.finrank ℂ (twisted σ H χ).invariants

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    [Finite G] [Finite Q] [Finite N] [Group.IsNilpotent N]

theorem index_iso {m : ℕ} (hc : ∀ x ∈ π.ker, ∀ y ∈ π.ker, Commute x y)
    (hm : Nat.card φ.ker ≤ m) (ht : indexTests ρ σ m) :
    Nonempty (ρ.Equiv σ) := by
  apply character_iso
  apply sub_eq_zero.mp
  funext g
  let H := cyclicPart π g
  let J := cyclicPart (φ.comp π) g
  let := Fintype.ofFinite H
  have t := ht J (cyclic_subnormal _ _) H (part_le π φ g) ((part_index π φ g).trans hm)
  have l := line_tests ρ σ H t
  refine recover_one (π.comp H.subtype).ker ?_ ⟨g,cyclic_mem π g⟩ (cyclic_split π g)
    (fun x : H => (ρ.character - σ.character) x) ?_ l
  · intro x hx y hy
    exact Subtype.ext (hc x hx y hy).eq
  · intro a x
    simp

end QV.Recovery
