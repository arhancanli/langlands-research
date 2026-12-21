import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Fintype.Basic

/-! Distinct simple perfect quotients give a surjective product map.
For algebraic groups the final rank comparison is a separate input. -/
namespace QV.Exchange
open Finset
variable {I H P : Type*} [Group H] [Group P]

theorem full_kernel_image [IsSimpleGroup P]
    (a b : H →* P) (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hne : a.ker ≠ b.ker) : a.ker.map b = ⊤ := by
  have hn : (a.ker.map b).Normal := Subgroup.Normal.map inferInstance b hb
  rcases Subgroup.Normal.eq_bot_or_eq_top (a.ker.map b) with hz|ht
  · have hle := (Subgroup.map_eq_bot_iff a.ker).mp hz
    have hnb : (b.ker.map a).Normal := Subgroup.Normal.map inferInstance a ha
    rcases Subgroup.Normal.eq_bot_or_eq_top (b.ker.map a) with h'|h'
    · exact (hne (le_antisymm hle ((Subgroup.map_eq_bot_iff b.ker).mp h'))).elim
    have he := Subgroup.comap_map_eq_self hle
    rw [h',Subgroup.comap_top] at he
    obtain ⟨y,hy⟩ := exists_ne (1:P)
    obtain ⟨x,hx⟩ := hb y
    have hx' : x ∈ b.ker := by rw [← he]; trivial
    exact (hy (hx.symm.trans (MonoidHom.mem_ker.mp hx'))).elim
  · exact ht

theorem meet_onto [Group.IsPerfect P] (a : H →* P)
    (K L : Subgroup H) [K.Normal] [L.Normal]
    (hk : K.map a = ⊤) (hl : L.map a = ⊤) : (K ⊓ L).map a = ⊤ := by
  have h := Subgroup.map_mono (f:=a) (Subgroup.commutator_le_inf K L)
  rw [Subgroup.map_commutator, hk, hl, ← commutator_def,
    Group.IsPerfect.commutator_eq_top] at h
  exact top_unique h

variable [IsSimpleGroup P] [Group.IsPerfect P]
variable (d : I → H →* P) (surj : ∀ i, Function.Surjective (d i))
    (distinct : Function.Injective (fun i => (d i).ker))

include surj distinct in
theorem isolate (i : I) (s : Finset I) (hi : i ∉ s) :
    ∃ K : Subgroup H, K.Normal ∧ K.map (d i) = ⊤ ∧ ∀ j ∈ s, K ≤ (d j).ker := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⊤,inferInstance, by rw [Subgroup.map_top,MonoidHom.range_eq_top]; apply surj,
      by simp⟩
  | @insert j t hj ih =>
    obtain ⟨K,hn,hk,ht⟩ := ih (fun h => hi (mem_insert_of_mem h))
    have hji : j ≠ i := by rintro rfl; exact hi (mem_insert_self _ _)
    have hm := full_kernel_image (d j) (d i) (surj j) (surj i) (distinct.ne hji)
    refine ⟨K ⊓ (d j).ker, inferInstance, meet_onto _ _ _ hk hm, ?_⟩
    intro l hl
    rcases mem_insert.mp hl with rfl|h
    · exact inf_le_right
    · exact inf_le_left.trans (ht l h)

include surj distinct in
theorem quotient_interpolation (s : Finset I) (v : I → P) :
    ∃ x : H, ∀ i ∈ s, d i x = v i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨K,_,hk,ht⟩ := isolate d surj distinct i t hi
    have hm : (d i x)⁻¹ * v i ∈ K.map (d i) := by rw [hk]; trivial
    obtain ⟨y,hy,he⟩ := Subgroup.mem_map.mp hm
    refine ⟨x*y,?_⟩
    intro j hj
    rw [map_mul]
    rcases mem_insert.mp hj with rfl|h
    · rw [he,mul_inv_cancel_left]
    · rw [MonoidHom.mem_ker.mp (ht j h hy),mul_one,hx j h]

include surj distinct in
theorem quotient_product [Fintype I] :
    Function.Surjective (fun x : H => fun i => d i x) := by
  intro v
  obtain ⟨x,hx⟩ := quotient_interpolation d surj distinct univ v
  exact ⟨x, funext fun i => hx i (mem_univ _)⟩

end QV.Exchange
