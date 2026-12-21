import CubeLinear

/-! Cardinality estimates for fibers of multiplication in a finite ring. -/
noncomputable section
open Finset
open scoped Classical
namespace QV.Cube
variable {R : Type*} [CommRing R] [Fintype R]

def kill (L : R) := univ.filter (fun y : R => L*y=0)
def nearKill (I : Ideal R) (L : R) := univ.filter (fun y : R => L*y ∈ I)

theorem fiber_mult (L b : R) (s : Finset R) :
    (s.filter (fun y => L*y=b)).card ≤ (kill L).card := by
  by_cases h : (s.filter (fun y => L*y=b)).Nonempty
  · obtain ⟨x,hx⟩ := h
    have he := (mem_filter.mp hx).2
    refine card_le_card_of_injOn (fun y => y-x) ?_ ?_
    · intro y hy
      have hw := (mem_filter.mp hy).2
      simp [kill,mul_sub,hw,he]
    · intro y _ z _ hy
      exact sub_left_inj.mp hy
  simp [not_nonempty_iff_eq_empty.mp h]

theorem near_card (I : Ideal R) [Fintype I] (L : R) :
    (nearKill I L).card ≤ Fintype.card I * (kill L).card := by
  let t := (univ : Finset I).map ⟨Subtype.val, Subtype.val_injective⟩
  have he : t.card = Fintype.card I := by simp [t]
  have hm : Set.MapsTo (fun y : R => L*y) (nearKill I L : Set R) t := by
    intro y hy
    exact mem_map.mpr ⟨⟨L*y,(mem_filter.mp hy).2⟩,mem_univ _,rfl⟩
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _ ∈ t, (kill L).card := sum_le_sum fun b _ => fiber_mult L b _
    _ = _ := by simp [he]

theorem kill_small (x y : R) : (kill x).card ≤ (kill (x*y)).card := by
  apply card_le_card
  intro z hz
  have he := (mem_filter.mp hz).2
  simp [kill,mul_right_comm x y z,he]

end QV.Cube
