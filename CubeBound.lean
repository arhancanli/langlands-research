import CubeCritical

/-! A two-dilate bound via reduction to the residue field and elementary
coset counts. The two divisor bounds are both available. -/
noncomputable section
open scoped Classical
open Finset
namespace QV.Cube
variable {R : Type*} [CommRing R] [Fintype R] {I J : Ideal R}
variable {k : Type*} [Field k] {f : R →+* k}

def rootSet (B : Rˣ) := univ.filter (fun x : Rˣ => x^3=B)

theorem roots_count (hf : ∀ a, f a ≠ 0 → IsUnit a) (h3 : IsUnit (3:R)) (B : Rˣ) :
    (rootSet B).card ≤ 3 := by
  have h : (Polynomial.nthRootsFinset 3 (f B.val)).card ≤ 3 :=
     (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  refine (card_le_card_of_injOn (fun x : Rˣ => f x.val) ?_ ?_).trans h
  · intro x hx
    have he := (mem_filter.mp hx).2
    apply (Polynomial.mem_nthRootsFinset (by decide : 0<3) _).mpr
    rw [← map_pow,← Units.val_pow_eq_pow_val,he]
  · intro x hx y hy hxy
    change f x.val = f y.val at hxy
    have hu : IsUnit (form x.val y.val) := by
      apply hf
      rw [form,map_add,map_add,map_pow,map_pow,map_mul,hxy]
      have hu := ((h3.mul (y.isUnit.pow 2)).map f).ne_zero
      rw [map_mul,map_ofNat,map_pow] at hu
      convert hu using 1
      ring
    have he : x^3=y^3 := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hp : x.val^3=y.val^3 := by rw [← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val,he]
    apply Units.ext
    rw [← sub_eq_zero]
    apply hu.mul_left_cancel
    rw [mul_zero]
    unfold form
    linear_combination hp

theorem roots_size (hf : ∀ a, f a ≠ 0 → IsUnit a) (h3 : IsUnit (3:R))
    (ψ : AddChar R ℂ) (B : Rˣ) : ‖roots ψ B‖ ≤ 3 := by
  have hh := roots_count hf h3 B
  rw [roots,← sum_filter]
  refine (norm_sum_le _ _).trans ?_
  simp only [AddChar.norm_apply,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hh

variable [Fintype I] {ψ : AddChar R ℂ}

theorem cubic_bound (hf : ∀ a, f a ≠ 0 → IsUnit a) (hp : ψ.IsPrimitive)
    (h : Null J) (hd : Dual J I)
    (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) (B : Rˣ) (T L : R)
    (hor : L=1-B.val ∨ L=T) :
    ‖cubicCorr ψ B T‖ ≤ 6 * (Fintype.card I : ℝ) * (kill L).card := by
  let C : ℕ := 2*(Fintype.card I*(kill L).card)
  have hh : ∀ ρ ∈ rootSet B, ‖wave ψ (3*(1-ρ.val)) T‖ ≤ (C : ℝ) := by
    intro ρ hρ
    have he := (mem_filter.mp hρ).2
    refine (wave_size hp h hd _ _).trans ?_
    apply Nat.cast_le.mpr
    apply critical_card hf h2
    rcases hor with rfl|rfl
    · exact diff_dilate B ρ he T h3
    · exact diff_cubic _ _ h3
  have hg : cubicCorr ψ B T = ∑ ρ ∈ rootSet B, wave ψ (3*(1-ρ.val)) T := by
    rw [rootSet,sum_filter]
    rfl
  rw [hg]
  refine ((norm_sum_le _ _).trans (sum_le_sum hh)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hn : ((rootSet B).card : ℝ) ≤ 3 := by exact_mod_cast roots_count hf h3 B
  apply (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg C)).trans
  unfold C
  push_cast
  exact le_of_eq (by ring)

end QV.Cube
