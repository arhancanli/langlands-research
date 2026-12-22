import Mathlib.LinearAlgebra.Matrix.Transvection

noncomputable section
namespace QV.Exterior

/-! Alternating matrices realize the second exterior power by
B ↦ g B gᵀ. Subtracting the input after a transvection isolates a
row and the corresponding column in every characteristic. -/

open Matrix
variable {I K : Type*} [DecidableEq I] [Fintype I] [Field K]

def alternating (B : Matrix I I K) :=
  (∀ i, B i i = 0) ∧ ∀ i j, B j i = -B i j

def blade (i j : I) : Matrix I I K :=
  Matrix.single i j 1 - Matrix.single j i 1

def step (k i : I) (B : Matrix I I K) : Matrix I I K :=
  transvection k i 1 * B * (transvection k i 1)ᵀ - B

def Stable (S : Submodule K (Matrix I I K)) :=
  ∀ g : Matrix I I K, g.det = 1 → ∀ B ∈ S, g * B * gᵀ ∈ S

theorem step_mem {S : Submodule K (Matrix I I K)} (h : Stable S)
    {B : Matrix I I K} (hb : B ∈ S) {i k : I} (hne : k ≠ i) : step k i B ∈ S :=
  S.sub_mem (h _ (det_transvection_of_ne _ _ hne 1) B hb) hb

theorem step_entry (k i x y : I) {B : Matrix I I K} (a : alternating B) :
    step k i B x y =
      (if x=k then B i y else 0) - (if y=k then B i x else 0) := by
  have ht : (transvection k i (1:K))ᵀ = transvection i k 1 := by
    simp [transvection]
  unfold step
  rw [ht,Matrix.sub_apply]
  by_cases hx : x=k <;> by_cases hy : y=k
  · subst x y
    simp [a.1,a.2 i k]
  · subst x
    simp [hy]
  · subst y
    simp [hx,a.2 i x]
  · simp [hx,hy]

theorem step_alt (k i : I) {B : Matrix I I K} (a : alternating B) :
    alternating (step k i B) := by
  constructor
  · intro x;rw [step_entry _ _ _ _ a,sub_self]
  · intro x y;rw [step_entry _ _ _ _ a,step_entry _ _ _ _ a,neg_sub]

omit [Fintype I] in
theorem blade_entry (i j x y : I) :
    (blade i j : Matrix I I K) x y =
      (if i=x ∧ j=y then 1 else 0) - (if j=x ∧ i=y then 1 else 0) := by
  simp [blade, Matrix.single_apply]

omit [Fintype I] in
theorem blade_flip (i j : I) : (blade j i : Matrix I I K) = -blade i j := by
  simp [blade]

omit [Fintype I] in
theorem blade_alt (i j : I) : alternating (blade i j : Matrix I I K) := by
  constructor
  · intro x;rw [blade_entry];simp [and_comm]
  · intro x y;rw [blade_entry,blade_entry,neg_sub];simp [and_comm]

end QV.Exterior
