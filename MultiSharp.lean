import MultiParity

/-! The simultaneous interval is sharp for an elementary abelian quotient
if both parities occur. The bound applies to all its parallel affine fibers. -/
namespace QV.Multiplicities
open Matrix Finset

open scoped Classical in
theorem prescribe (k t : ℕ) (hk : 2 ≤ k) (ht : 1 ≤ t) (hu : t ≤ 2^k) :
    ∃ (I Ω : Type) (_i : Fintype I) (_d : DecidableEq I) (_o : Fintype Ω)
      (_n : Nonempty Ω) (f : Ω → Matrix I I Bit),
      Fintype.card I = k ∧ rectangular f ∧ #{B | localTests f B ∧ B.det ≠ 0} = t := by
  obtain ⟨I,Ω,hI,hD,hO,hΩ,f,hk',hr,he⟩ := realize_every k t hk ht hu
  exact ⟨I,Ω,hI,hD,hO,hΩ,f,hk',hr,(count_tests _ hr).trans he⟩

open scoped Classical in
theorem simultaneous_tests (k t : ℕ) (ht : t ≤ 2^k) :
    ∃ b : Fin (k+1) → Bit,
      #{B | localTests (arrow b) B ∧ B.det ≠ 0} = t := by
  obtain ⟨b,hb⟩ := simultaneous k t ht
  exact ⟨b,(count_tests _ (same_positions b)).trans hb⟩

variable {I Ω : Type} [LinearOrder I] [Fintype I] [Fintype Ω] [AddCommGroup Ω]

def degreeCount (B : Ω → Matrix I I Bit) : ℕ := #{x | (B x).det ≠ 0}

omit [AddCommGroup Ω] in
theorem mod_two (B : Ω → Matrix I I Bit) :
    (degreeCount B : Bit) = ∑ x, (B x).det := by
  have hv : ∀ a : Bit, a.val = if a ≠ 0 then 1 else 0 := by decide +kernel
  have h : degreeCount B = ∑ x, (B x).det.val := by
    simp only [degreeCount,hv,← card_filter]
  rw [h,Nat.cast_sum]
  simp

theorem even_count (hΩ : ∀ x : Ω, x+x = 0)
    {B : Ω → Matrix I I Bit} (ha : affineFamily B)
    (hbig : 2^(Fintype.card I / 2) < Fintype.card Ω) :
    degreeCount B % 2 = 0 := by
  rw [← ZMod.val_natCast,mod_two,large_even hΩ ha hbig]
  rfl

omit [Fintype Ω] [LinearOrder I] [Fintype I] in
theorem parallel_affine {B : Ω → Matrix I I Bit} (ha : affineFamily B)
    {D : Matrix I I Bit} (hs : ∀ i j, D i j = D j i) (hz : ∀ i, D i i = 0) :
    affineFamily (fun p : Ω × Bit => B p.1 + p.2 • D) := by
  refine ⟨?_,?_,?_⟩
  · intro p i j
    simp only [Matrix.add_apply,Matrix.smul_apply,hs i j,ha.1 _ i j]
  · intro p i
    simp [hz,ha.2.1]
  · intro x y z
    simp only [Prod.fst_add,Prod.snd_add,ha.2.2,add_smul]
    ac_rfl

theorem parity_parallel (hΩ : ∀ x : Ω, x+x = 0)
    {B : Ω → Matrix I I Bit} (ha : affineFamily B)
    {D : Matrix I I Bit} (hs : ∀ i j, D i j = D j i) (hz : ∀ i, D i i = 0)
    (hbig : 2^(Fintype.card I / 2) ≤ Fintype.card Ω) :
    degreeCount B % 2 = degreeCount (fun x => B x + D) % 2 := by
  have hΩ' (x : Ω × Bit) : x+x = 0 := Prod.ext (hΩ x.1) (xor_self _)
  have hbig' : 2^(Fintype.card I / 2) < Fintype.card (Ω × Bit) := by
    rw [Fintype.card_prod,ZMod.card]
    have h := Fintype.card_pos (α := Ω)
    omega
  have h := large_even hΩ' (parallel_affine ha hs hz) hbig'
  rw [Fintype.sum_prod_type, sum_comm] at h
  have h01 : (univ : Finset Bit) = {0,1} := by decide +kernel
  rw [h01,sum_insert (by decide),sum_singleton] at h
  simp only [zero_smul,add_zero,one_smul] at h
  rw [← ZMod.natCast_eq_natCast_iff',mod_two,mod_two]
  exact add_right_cancel (h.trans (xor_self _).symm)

omit [AddCommGroup Ω] in
theorem count_bound (B : Ω → Matrix I I Bit) : degreeCount B ≤ Fintype.card Ω :=
  (card_filter_le _ _).trans_eq (card_univ)

theorem mixed_cap {k d : ℕ} (hI : Fintype.card I = 2*(k+1))
    (hΩ : ∀ x : Ω, x+x = 0) (hd : Fintype.card Ω = 2^d)
    {B : Ω → Matrix I I Bit} (ha : affineFamily B)
    {D : Matrix I I Bit} (hs : ∀ i j, D i j = D j i) (hz : ∀ i, D i i = 0)
    (hm : degreeCount B % 2 ≠ degreeCount (fun x => B x + D) % 2)
    (C : Ω → Matrix I I Bit) : degreeCount C ≤ 2^k := by
  have h : Fintype.card Ω < 2^(Fintype.card I / 2) :=
    lt_of_not_ge (fun e => hm (parity_parallel hΩ ha hs hz e))
  rw [hd,hI,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
  have hd' : d ≤ k := Nat.lt_succ_iff.mp (lt_of_not_ge (fun e =>
    (not_le.mpr h) (Nat.pow_le_pow_right (by decide) e)))
  exact (count_bound C).trans (hd.trans_le (Nat.pow_le_pow_right (by decide) hd'))

end QV.Multiplicities
