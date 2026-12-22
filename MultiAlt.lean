import MultiAll

/-! Turning the independent position choices into constraints on an alternating
matrix. A choice at a position must be witnessed by one of the given samples.
We prove that this entrywise condition suffices. -/
namespace QV.Multiplicities
open Matrix Finset
variable {I Ω : Type}

def fits (f : Ω → Matrix I I Bit) (M : Matrix I I Bit) : Prop :=
  ∀ i j, ∃ x, f x i j = M i j

theorem fit_on [Nonempty Ω] (f : Ω → Matrix I I Bit) (hf : rectangular f)
    (M : Matrix I I Bit) (h : fits f M) (s : Finset (I × I)) :
    ∃ x, ∀ p ∈ s, f x p.1 p.2 = M p.1 p.2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary Ω, by simp⟩
  | @insert p s hp ih =>
    obtain ⟨x,hx⟩ := h p.1 p.2
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := hf.2 (fun i j => decide ((i,j) = p)) x y
    refine ⟨z,?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl|h'
    · simpa [hx] using hz q.1 q.2
    · have hne : q ≠ p := fun e => hp (e ▸ h')
      simpa [hne,hy q h'] using hz q.1 q.2

theorem fits_iff [Fintype I] [Nonempty Ω] (f : Ω → Matrix I I Bit) (hf : rectangular f)
    (M : Matrix I I Bit) : fits f M ↔ ∃ x, f x = M := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := fit_on f hf M h univ
    exact ⟨x, Matrix.ext fun i j => hx (i,j) (mem_univ _)⟩
  · rintro ⟨x,rfl⟩
    exact fun _ _ => ⟨x,rfl⟩

def altBlock (M : Matrix I I Bit) : Matrix (I ⊕ I) (I ⊕ I) Bit :=
  fromBlocks 0 M M.transpose 0

def alternating (B : Matrix (I ⊕ I) (I ⊕ I) Bit) : Prop :=
  (∀ i, B i i = 0) ∧ (∀ i j, B i j = B j i)

theorem altBlock_alt (M : Matrix I I Bit) : alternating (altBlock M) := by
  constructor
  · rintro (i|i) <;> rfl
  · rintro (i|i) (j|j) <;> rfl

theorem bit_sq : ∀ a : Bit, a * a = a := by decide +kernel

theorem altBlock_det [Fintype I] [DecidableEq I] (M : Matrix I I Bit) :
    (altBlock M).det = M.det := by
  have h := det_mul (altBlock M) (altBlock M)
  rw [bit_sq] at h
  symm
  rw [← h, altBlock, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    det_fromBlocks_zero₂₁, det_mul, det_transpose, bit_sq]

def localTests (f : Ω → Matrix I I Bit) (B : Matrix (I ⊕ I) (I ⊕ I) Bit) : Prop :=
  alternating B ∧ (∀ i j, B (.inl i) (.inl j) = 0) ∧
    (∀ i j, B (.inr i) (.inr j) = 0) ∧
    (∀ i j, ∃ x, f x i j = B (.inl i) (.inr j))

theorem tests_iff [Fintype I] [Nonempty Ω] (f : Ω → Matrix I I Bit) (hf : rectangular f)
    (B : Matrix (I ⊕ I) (I ⊕ I) Bit) :
    localTests f B ↔ ∃ x, altBlock (f x) = B := by
  constructor
  · rintro ⟨⟨_,hs⟩,hl,hr,h⟩
    let M := Matrix.of fun i j => B (.inl i) (.inr j)
    obtain ⟨x,hx⟩ := (fits_iff f hf M).mp h
    refine ⟨x,?_⟩
    rw [hx]
    ext (i|i) (j|j)
    · exact (hl _ _).symm
    · rfl
    · exact hs _ _
    · exact (hr _ _).symm
  · rintro ⟨x,rfl⟩
    exact ⟨altBlock_alt _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => ⟨x,rfl⟩⟩

theorem altBlock_injective : Function.Injective (altBlock (I := I)) := by
  intro M N e
  ext i j
  exact congrArg (fun B : Matrix (I ⊕ I) (I ⊕ I) Bit => B (.inl i) (.inr j)) e

open scoped Classical in
theorem count_tests [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]
    (f : Ω → Matrix I I Bit) (hf : rectangular f) :
    #{B | localTests f B ∧ B.det ≠ 0} = ∑ x, (f x).det.val := by
  have hv : ∀ a : Bit, a.val = if a ≠ 0 then 1 else 0 := by decide +kernel
  simp only [hv,← card_filter]
  symm
  refine card_bij (fun x _ => altBlock (f x)) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(tests_iff _ hf _).mpr ⟨x,rfl⟩,
      by rw [altBlock_det]; exact (mem_filter.mp hx).2⟩
  · intro x _ y _ e
    exact hf.1 (altBlock_injective e)
  · intro B hB
    obtain ⟨_,ht,hd⟩ := mem_filter.mp hB
    obtain ⟨x,rfl⟩ := (tests_iff _ hf _).mp ht
    rw [altBlock_det] at hd
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hd⟩,rfl⟩

end QV.Multiplicities
