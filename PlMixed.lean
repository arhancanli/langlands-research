import Mathlib.LinearAlgebra.Matrix.Rank

/-!
A mixed spectral matrix can have complex weights. Vanishing individual
entries or a zero sum of the weights do not lower the dimension. The
two evaluation arrays can even come from different spanning families.
-/
namespace QV.Plancherel
open Matrix
variable {I J X Y F : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Field F]

theorem mixed_rank (A : Matrix I X F) (B : Matrix X J F) (D : Matrix X X F)
    (ha : Function.Surjective A.vecMul) (hb : Function.Surjective B.mulVec) :
    (A * D * B).rank = D.rank := by
  have ha' := vecMul_surjective_iff_rank_eq_card.mp ha
  have hb' := mulVec_surjective_iff_rank_eq_card.mp hb
  have h₁ := rank_mul_ge A D
  have h₂ := rank_mul_ge (A * D) B
  have h₃ := rank_mul_le_right A D
  have h₄ := rank_mul_le_left (A * D) B
  omega

theorem spans_rank (U : Matrix I Y F) (V : Matrix Y J F)
    (hu : Function.Surjective U.vecMul) (hv : Function.Surjective V.mulVec) :
    (U * V).rank = Fintype.card Y := by
  classical
  simpa using mixed_rank U V 1 hu hv

variable [DecidableEq X] [DecidableEq F]

theorem weight_support (p w : X → F) (hp : ∀ x, p x ≠ 0) :
    (diagonal (fun x => p x * w x)).rank = Fintype.card {x // w x ≠ 0} := by
  rw [rank_diagonal]
  simp [hp]

theorem mixed_multiplicity (U : Matrix I Y F) (V : Matrix Y J F)
    (A : Matrix I X F) (B : Matrix X J F) (p w : X → F)
    (hu : Function.Surjective U.vecMul) (hv : Function.Surjective V.mulVec)
    (ha : Function.Surjective A.vecMul) (hb : Function.Surjective B.mulVec)
    (hp : ∀ x, p x ≠ 0)
    (h : U * V = A * diagonal (fun x => p x * w x) * B) :
    Fintype.card Y = Fintype.card {x // w x ≠ 0} := by
  rw [← spans_rank U V hu hv, h, mixed_rank _ _ _ ha hb, weight_support p w hp]

theorem independent_signal (A : Matrix I X F) (B : Matrix X J F) (p w : X → F)
    (ha : Function.Surjective A.vecMul) (hb : Function.Surjective B.mulVec)
    (hp : ∀ x, p x ≠ 0) {x : X} (hx : w x ≠ 0) :
    A * diagonal (fun t => p t * w t) * B ≠ 0 := by
  intro hz
  have h := mixed_rank A B (diagonal (fun t => p t * w t)) ha hb
  rw [hz, rank_zero, weight_support p w hp] at h
  exact (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩)) h.symm

end QV.Plancherel
