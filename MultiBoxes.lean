import MultiCount

/-! A coordinate box is closed under entrywise splicing with any
mask. Its parametrization is injective. A free upper-right position
in a block extension doubles the count without changing the determinant. -/
namespace QV.Multiplicities
open Matrix
variable {I Ω : Type}

def rectangular (f : Ω → Matrix I I Bit) : Prop :=
  Function.Injective f ∧
  ∀ (s : I → I → Bool) x y, ∃ z, ∀ i j, f z i j = if s i j then f x i j else f y i j

def realizes (k t : ℕ) : Prop :=
  ∃ (I Ω : Type) (_i : Fintype I) (_d : DecidableEq I) (_o : Fintype Ω)
    (_n : Nonempty Ω) (f : Ω → Matrix I I Bit),
    Fintype.card I = k ∧ rectangular f ∧ (∑ x, (f x).det.val) = t

variable {k : ℕ}

theorem arrow_zero (b : Fin (k+1) → Bit) (u : Fin k → Bit)
    (i : Fin (k+1)) : arrow b u i 0 = b i := by simp [arrow]

theorem arrow_succ (b : Fin (k+1) → Bit) (u : Fin k → Bit)
    (i : Fin (k+1)) (j : Fin k) :
    arrow b u i j.succ =
      (if i = j.succ then 1 else 0) - (if i = j.castSucc then u j else 0) := by
  simp [arrow,upper,shift,one_apply]

def splice (s : Fin (k+1) → Fin (k+1) → Bool) (u v : Fin k → Bit) (j : Fin k) :=
  if s j.castSucc j.succ then u j else v j

theorem splice_arrow (s : Fin (k+1) → Fin (k+1) → Bool) (u v : Fin k → Bit)
    (a b c : Fin (k+1) → Bit) (h : ∀ i, c i = if s i 0 then a i else b i)
    (i j : Fin (k+1)) :
    arrow c (splice s u v) i j = if s i j then arrow a u i j else arrow b v i j := by
  cases j using Fin.cases with
  | zero => simp only [arrow_zero,h]
  | succ j =>
    simp only [arrow_succ,splice]
    by_cases hi : i = j.castSucc
    · subst i
      cases he : s j.castSucc j.succ <;> simp
    · simp [hi]

theorem same_positions (b : Fin (k+1) → Bit) : rectangular (arrow b) := by
  refine ⟨arrow_param b,fun s x y => ⟨splice s x y,?_⟩⟩
  exact splice_arrow s x y b b b (fun _ => by simp)

theorem free_box {b : Bit → Fin (k+1) → Bit} (h : freeLast b) :
    rectangular (fun p : Bit × (Fin k → Bit) => arrow (b p.1) p.2) := by
  refine ⟨free_injective h,?_⟩
  rintro s ⟨x,u⟩ ⟨y,v⟩
  let z := if s (Fin.last k) 0 then x else y
  refine ⟨(z,splice s u v), splice_arrow s u v (b x) (b y) (b z) ?_⟩
  intro i
  cases i using Fin.lastCases with
  | last => simp only [h.1,z]
  | cast i =>
    split
    · exact h.2 _ _ _
    · exact h.2 _ _ _

theorem realize_odd (k t : ℕ) (ht : t < 2^(k+1)) (ho : t % 2 = 1) :
    realizes (k+1) t := by
  obtain ⟨b,h,e⟩ := odd_sizes k t ht ho
  refine ⟨Fin (k+1),Bit × (Fin k → Bit),inferInstance,inferInstance,
    inferInstance,inferInstance,_,Fintype.card_fin _, free_box h,?_⟩
  rw [Fintype.sum_prod_type]
  exact e

variable [DecidableEq I]

def extendBlock (i₀ : I) (M : Matrix I I Bit) (b : Bit) : Matrix (I ⊕ Unit) (I ⊕ Unit) Bit :=
  fromBlocks M (Matrix.of fun i _ => if i = i₀ then b else 0) 0 1

theorem extend_injective (i₀ : I) (f : Ω → Matrix I I Bit) (hf : Function.Injective f) :
    Function.Injective (fun p : Ω × Bit => extendBlock i₀ (f p.1) p.2) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ e
  have e₁ : f x = f y := by
    ext i j
    exact congrArg (fun M : Matrix (I ⊕ Unit) (I ⊕ Unit) Bit =>
      M (Sum.inl i) (Sum.inl j)) e
  have e₂ := congrArg (fun M : Matrix (I ⊕ Unit) (I ⊕ Unit) Bit =>
    M (Sum.inl i₀) (Sum.inr ())) e
  have e₃ : a = b := by simpa [extendBlock] using e₂
  exact Prod.ext (hf e₁) e₃

theorem extend_rectangular (i₀ : I) (f : Ω → Matrix I I Bit) (h : rectangular f) :
    rectangular (fun p : Ω × Bit => extendBlock i₀ (f p.1) p.2) := by
  refine ⟨extend_injective i₀ f h.1,?_⟩
  rintro s ⟨x,a⟩ ⟨y,b⟩
  obtain ⟨z,hz⟩ := h.2 (fun i j => s (.inl i) (.inl j)) x y
  refine ⟨(z,if s (.inl i₀) (.inr ()) then a else b),?_⟩
  rintro (i|i) (j|j)
  · exact hz i j
  · cases j
    by_cases he : i = i₀ <;> simp [extendBlock,he]
  · simp [extendBlock]
  · simp [extendBlock]

theorem extend_det [Fintype I] (i₀ : I) (M : Matrix I I Bit) (b : Bit) :
    (extendBlock i₀ M b).det = M.det := by
  rw [extendBlock,det_fromBlocks_zero₂₁,det_one,mul_one]

theorem double_size {t : ℕ} (hk : 0 < k) (h : realizes k t) :
    realizes (k+1) (t*2) := by
  obtain ⟨I,Ω,hI,hD,hO,hΩ,f,hk',hr,he⟩ := h
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (hk' ▸ hk : 0 < Fintype.card I)
  refine ⟨I ⊕ Unit, Ω × Bit, inferInstance, inferInstance, inferInstance, inferInstance,
    _,by simp [hk'], extend_rectangular i₀ f hr,?_⟩
  rw [Fintype.sum_prod_type,← he,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  simp [extend_det,mul_two,two_mul]

end QV.Multiplicities
