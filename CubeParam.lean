import CubeBlock
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Exact parametrization of the surviving triples, with multiplicities. -/
noncomputable section
open Finset
namespace QV.Cube
variable {R : Type*} [CommRing R] {I : Ideal R}
variable {d : R}

theorem block_inj (h : Null I) (hd : d*3=1) :
    Function.Injective (fun u : Rˣ × I × I => block h u.1 u.2.1 u.2.2) := by
  rintro ⟨t,a,b⟩ ⟨s,c,e⟩ he
  change block h t a b = block h s c e at he
  have ht : t=s := by
    have hp := congrArg phase he
    rw [block_phase, block_phase] at hp
    apply Units.ext
    linear_combination d*hp - (t.val-s.val)*hd
  subst s
  have ha := congrArg (fun v : Triple R => v.1.val) he
  have hb := congrArg (fun v : Triple R => v.2.1.val) he
  simp only [block,translate_val,add_right_inj] at ha hb
  exact Prod.ext rfl (Prod.ext (Subtype.ext ha) (Subtype.ext hb))

theorem exists_block (h : Null I) (hd : d*3=1) (v : Triple R) (hv : stationary I v) :
    ∃ (t : Rˣ) (a b : I), block h t a b = v := by
  rcases v with ⟨x,y,z⟩
  change x.val-z.val ∈ I ∧ y.val-z.val ∈ I at hv
  let e : I := ⟨d*((x.val-z.val)+(y.val-z.val)),I.mul_mem_left _ (I.add_mem hv.1 hv.2)⟩
  let t := translate h z e
  have ht : t.val = z.val+e.val := translate_val h z e
  have h3 : 3*t.val = x.val+y.val+z.val := by
    rw [ht]
    unfold e
    dsimp
    linear_combination (x.val+y.val-2*z.val)*hd
  let a : I := ⟨x.val-t.val, by
    rw [ht, show x.val-(z.val+e.val)=(x.val-z.val)-e.val by ring]
    exact I.sub_mem hv.1 e.property⟩
  let b : I := ⟨y.val-t.val, by
    rw [ht, show y.val-(z.val+e.val)=(y.val-z.val)-e.val by ring]
    exact I.sub_mem hv.2 e.property⟩
  refine ⟨t,a,b,Prod.ext (Units.ext ?_) (Prod.ext (Units.ext ?_) (Units.ext ?_))⟩
  · simp [block,a]
  · simp [block,b]
  · change (translate h t (-(a+b))).val = z.val
    rw [translate_val]
    change t.val+ -((x.val-t.val)+(y.val-t.val)) = _
    linear_combination h3

open scoped Classical
variable [Fintype R] [Fintype I]

theorem stationary_sum (h : Null I) (hd : d*3=1) (z : Rˣ) (f : R → ℂ) :
    ∑ v : Triple R, (if product v=z ∧ stationary I v then f (phase v) else 0) =
      (Fintype.card I : ℂ)^2 * ∑ t : Rˣ, (if t^3=z then f (3*t.val) else 0) := by
  let g (v : Triple R) := if product v=z ∧ stationary I v then f (phase v) else 0
  let F (u : Rˣ × I × I) := block h u.1 u.2.1 u.2.2
  have ht : ∑ v, g v = ∑ u, g (F u) := by
    rw [← Finset.sum_image (block_inj h hd).injOn (f:=g)]
    symm
    refine sum_subset (subset_univ _) ?_
    intro v _ hv
    by_cases hvs : stationary I v
    · obtain ⟨t,a,b,he⟩ := exists_block h hd v hvs
      exact False.elim (hv (mem_image.mpr ⟨(t,a,b),mem_univ _,he⟩))
    · simp [g,hvs]
  have hu (u : Rˣ × I × I) :
      g (F u) = (if u.1^3=z then f (3*u.1.val) else 0) := by
    unfold g F
    simp only [block_phase,block_stat,and_true,show product (block h u.1 u.2.1 u.2.2)=u.1^3 from stationary_product h _ _ _]
  change ∑ v, g v = _
  rw [ht]
  simp_rw [hu]
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  simp [Fintype.card_prod, sq, nsmul_eq_mul]

end QV.Cube
