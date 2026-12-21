import CubeBlock
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Similarities of the binary quadratic form over every finite commutative
ring with 2 and 3 invertible. First solve in all residue fields at once. -/
noncomputable section
open scoped Classical
namespace QV.Cube
variable {R : Type*} [CommRing R]

def form (x y : R) := x^2 + x*y + y^2

open Polynomial in
theorem form_field {F : Type*} [Field F] [Finite F] (h2 : IsUnit (2:F))
    (h3 : IsUnit (3:F)) (u : F) : ∃ a b : F, form a b = u := by
  let _ := Fintype.ofFinite F
  have hc : ringChar F ≠ 2 := by
    intro h
    have he : ((ringChar F : ℕ) : F)=0 := ringChar.Nat.cast_ringChar
    rw [h] at he
    exact h2.ne_zero (by simpa using he)
  have hf : (X^2 - C u).degree = 2 := degree_X_pow_sub_C (by decide) _
  have hg : (C (3:F) * X^2).degree = 2 := by
    rw [degree_C_mul h3.ne_zero]
    exact degree_X_pow 2
  obtain ⟨a,b,he⟩ := FiniteField.exists_root_sum_quadratic hf hg
    (FiniteField.odd_card_of_char_ne_two hc)
  simp only [eval_sub,eval_pow,eval_X,eval_C,eval_mul] at he
  refine ⟨a-b,2*b,?_⟩
  unfold form
  linear_combination he

abbrev MaxSet (R : Type*) [CommRing R] := {I : Ideal R // I.IsMaximal}

def red (M : MaxSet R) := Ideal.Quotient.mk M.val

theorem red_unit {x : R} (h : ∀ M : MaxSet R, IsUnit (red M x)) : IsUnit x := by
  by_contra hx
  obtain ⟨I,hi,hle⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (mt Ideal.span_singleton_eq_top.mp hx)
  let _ : I.IsMaximal := hi
  have he : Ideal.Quotient.mk I x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (Set.mem_singleton _)))
  have hu : IsUnit (Ideal.Quotient.mk I x) := h ⟨I,hi⟩
  exact hu.ne_zero he

variable [Finite R]

theorem lift_all (v : ∀ M : MaxSet R, R ⧸ M.val) : ∃ x : R, ∀ M, red M x = v M := by
  have hh : Pairwise (Function.onFun IsCoprime (fun M : MaxSet R => M.val)) := by
    intro M N hn
    let _ := M.property
    let _ := N.property
    exact Ideal.isCoprime_of_isMaximal (fun h => hn (Subtype.ext h))
  obtain ⟨q,hq⟩ := (Ideal.quotientInfRingEquivPiQuotient _ hh).surjective v
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨x,fun M => congrFun hq M⟩

theorem residue_repr (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) (u : R) :
    ∃ a b : R, ∀ M : MaxSet R, red M (form a b) = red M u := by
  have hf (M : MaxSet R) : ∃ a b : R ⧸ M.val, form a b = red M u := by
    let _ := M.property
    let _ := Ideal.Quotient.field M.val
    let _ : Finite (R ⧸ M.val) := Finite.of_surjective (red M) Ideal.Quotient.mk_surjective
    apply form_field _ _ (red M u)
    · simpa only [map_ofNat] using h2.map (red M)
    · simpa only [map_ofNat] using h3.map (red M)
  choose a b he using hf
  obtain ⟨v,hv⟩ := lift_all a
  obtain ⟨w,hw⟩ := lift_all b
  exact ⟨v,w,fun M => by simp only [form,map_add,map_mul,map_pow,hv,hw]; exact he M⟩

end QV.Cube
