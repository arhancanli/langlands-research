import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Int

noncomputable section
namespace QV.Switch

open Finset

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

/-- Signed generic lengths paired against the intersection multiplicities
with a fixed special generic point. -/
def cycle (mass : ι → ℤ) (intersection : ι → ℕ) : ℤ :=
  ∑ i, mass i * (intersection i : ℤ)

theorem cycle_single (mass : ι → ℤ) (e : ι → ℕ) (i : ι)
    (h : ∀ j, j ≠ i → e j = 0) : cycle mass e = mass i * (e i : ℤ) := by
  unfold cycle
  apply sum_eq_single i
  · intro j _ hj
    rw [h j hj]
    simp
  · simp

theorem cycle_detects (mass : ι → ℤ) (e : ι → ℕ) (i : ι)
    (h : ∀ j, j ≠ i → e j = 0) (hi : 0 < e i) :
    cycle mass e ≠ 0 ↔ mass i ≠ 0 := by
  rw [cycle_single mass e i h, mul_ne_zero_iff]
  simp [hi.ne']

theorem cycle_comparison {a : ι → ℤ} {b : κ → ℤ} {e : ι → ℕ} {f : κ → ℕ}
    {i : ι} {j : κ} (he : ∀ k, k ≠ i → e k = 0) (hi : 0 < e i)
    (hf : ∀ k, k ≠ j → f k = 0) (hj : 0 < f j)
    (eq : cycle a e = cycle b f) : a i ≠ 0 ↔ b j ≠ 0 := by
  rw [← cycle_detects a e i he hi, ← cycle_detects b f j hf hj, eq]

/-- A single generic Euler number is used at two *different* special
points. The four local intersection lengths can be unrelated. -/
theorem two_specializations {a : ι → ℤ} {b : κ → ℤ} {c : τ → ℤ}
    {e : ι → ℕ} {f g : κ → ℕ} {h : τ → ℕ} {i : ι} {j : κ} {k : τ}
    (he : ∀ t, t ≠ i → e t = 0) (hi : 0 < e i)
    (hf : ∀ t, t ≠ j → f t = 0) (hj : 0 < f j)
    (hg : ∀ t, t ≠ j → g t = 0) (hj' : 0 < g j)
    (hh : ∀ t, t ≠ k → h t = 0) (hk : 0 < h k)
    (left : cycle a e = cycle b f) (right : cycle b g = cycle c h)
    (ha : a i ≠ 0) : b j ≠ 0 ∧ c k ≠ 0 := by
  have hb := (cycle_comparison he hi hf hj left).mp ha
  exact ⟨hb, (cycle_comparison hg hj' hh hk right).mp hb⟩

theorem euler_single_degree {d : ι} (lengths : ι → ℕ) (sign : ι → ℤ)
    (hp : 0 < lengths d) (hs : sign d = 1 ∨ sign d = -1)
    (hd : ∀ j, j ≠ d → lengths j = 0) : cycle sign lengths ≠ 0 := by
  rw [cycle_detects sign lengths d hd hp]
  rcases hs with h|h <;> rw [h] <;> decide

/-- A test for the error of replacing uniqueness by nonempty incidence. -/
theorem cancellation_two_branches :
    cycle (fun b : Bool => if b then 1 else -1) (fun _ => 1) = 0 := by
  simp [cycle]

end QV.Switch
