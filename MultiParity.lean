import MultiAlt
import Mathlib.Data.Fintype.Pigeonhole

/-! Parity of the invertible locus of an affine family of alternating matrices.
Inverse permutations cancel in pairs. For an involution the product is supported
on at most half the index set of independent entries. -/
namespace QV.Multiplicities
open Matrix Finset Equiv
variable {I Ω : Type}

theorem xor_self : ∀ a : Bit, a + a = 0 := by decide +kernel

theorem xor_triple : ∀ a b : Bit, a + b + b = a := by
  intro a b
  rw [add_assoc,xor_self,add_zero]

variable [LinearOrder I] [Fintype I]
def leftEnds (σ : Perm I) := univ.filter fun i => i < σ i

theorem left_bound (σ : Perm I) (hi : ∀ i, σ (σ i) = i) :
    (leftEnds σ).card * 2 ≤ Fintype.card I := by
  let g : ↥(leftEnds σ) × Bool → I :=
    fun p => if p.2 then p.1.val else σ p.1.val
  have hg : Function.Injective g := by
    rintro ⟨⟨i,hi'⟩,a⟩ ⟨⟨j,hj'⟩,b⟩
    have ei := (mem_filter.mp hi').2
    have ej := (mem_filter.mp hj').2
    cases a <;> cases b <;> simp [g]
    · intro h
      subst j
      rw [hi] at ej
      exact (not_lt_of_ge ei.le ej).elim
    · intro h
      subst i
      rw [hi] at ei
      exact (not_lt_of_ge ej.le ei).elim
  simpa using Fintype.card_le_of_injective g hg

variable [Fintype Ω] [AddCommGroup Ω]

def affineFamily (B : Ω → Matrix I I Bit) : Prop :=
  (∀ x i j, B x i j = B x j i) ∧ (∀ x i, B x i i = 0) ∧
    (∀ x y z, B (x+y+z) = B x + B y + B z)

omit [Fintype Ω] in
theorem collision_null {B : Ω → Matrix I I Bit} (ha : affineFamily B)
    (σ : Perm I) (hi : ∀ i, σ (σ i) = i)
    {u v : Ω} (h : ∀ i ∈ leftEnds σ, B u (σ i) i = B v (σ i) i)
    (x : Ω) (i : I) : B (x+u+v) (σ i) i = B x (σ i) i := by
  have e : B u (σ i) i = B v (σ i) i := by
    rcases lt_trichotomy i (σ i) with hl|he|hr
    · exact h i (mem_filter.mpr ⟨mem_univ _,hl⟩)
    · rw [← he,ha.2.1,ha.2.1]
    · have h' := h (σ i) (mem_filter.mpr ⟨mem_univ _,by rw [hi]; exact hr⟩)
      rw [hi] at h'
      rw [ha.1 u,ha.1 v]
      exact h'
  rw [ha.2.2,Matrix.add_apply,Matrix.add_apply,e,xor_triple]

def detTerm (σ : Perm I) (M : Matrix I I Bit) : Bit :=
  Perm.sign σ • ∏ i, M (σ i) i

theorem term_inverse (σ : Perm I) (M : Matrix I I Bit) (hs : ∀ i j, M i j = M j i) :
    detTerm σ⁻¹ M = detTerm σ M := by
  unfold detTerm
  rw [Perm.sign_inv, ← Equiv.prod_comp σ (fun i => M (σ⁻¹ i) i)]
  congr 1
  apply prod_congr rfl
  intro i _
  simp [hs i (σ i)]

theorem involution_cancel (hΩ : ∀ x : Ω, x+x = 0)
    {B : Ω → Matrix I I Bit} (ha : affineFamily B)
    (hbig : 2^(Fintype.card I / 2) < Fintype.card Ω)
    (σ : Perm I) (hi : ∀ i, σ (σ i) = i) :
    (∑ x, detTerm σ (B x)) = 0 := by
  let eval : Ω → (↥(leftEnds σ) → Bit) := fun x i => B x (σ i) i
  have hn := left_bound σ hi
  have hc : Fintype.card (↥(leftEnds σ) → Bit) < Fintype.card Ω := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hbig
  obtain ⟨u,v,hne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt eval hc
  have he (i) (h' : i ∈ leftEnds σ) : B u (σ i) i = B v (σ i) i :=
    congrFun h ⟨i,h'⟩
  refine sum_ninvolution (fun x => x+u+v) ?_ ?_ (fun _ => mem_univ _) ?_
  · intro x
    simp only [detTerm,collision_null ha σ hi he,xor_self]
  · intro x _ e
    exact hne (add_right_cancel (b := v) (a := u) (c := v) (by
      rw [hΩ]
      exact add_left_cancel (a := x) (by rw [← add_assoc,e,add_zero])))
  · intro x
    calc
      _ = x + (u+u) + (v+v) := by ac_rfl
      _ = x := by rw [hΩ,hΩ,add_zero,add_zero]

theorem large_even (hΩ : ∀ x : Ω, x+x = 0)
    {B : Ω → Matrix I I Bit} (ha : affineFamily B)
    (hbig : 2^(Fintype.card I / 2) < Fintype.card Ω) :
    (∑ x, (B x).det) = 0 := by
  simp only [Matrix.det_apply]
  rw [sum_comm]
  refine sum_ninvolution (fun σ : Perm I => σ⁻¹) ?_ ?_ (fun _ => mem_univ _) inv_inv
  · intro σ
    change (∑ x, detTerm σ (B x)) + (∑ x, detTerm σ⁻¹ (B x)) = 0
    simp only [term_inverse σ _ (ha.1 _),xor_self]
  · intro σ hn e
    apply hn
    refine involution_cancel hΩ ha hbig σ ?_
    intro i
    have h : σ⁻¹ (σ i) = i := by simp
    rwa [e] at h

end QV.Multiplicities
