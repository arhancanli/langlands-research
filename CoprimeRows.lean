import CoprimeSpan

namespace QV.Coprime
open Matrix

variable {k I : Type*} [Field k] [DecidableEq I] [AddGroup I]

/-- The matrix acts on functions by x(i) ↦ d(i) x(i+s). -/
def weightedShift (d : I → k) (s : I) : Matrix I I k :=
  Matrix.of fun i j => if i + s = j then d i else 0

def replace (d : I → k) (z : k) (i t : I) : k := if t = i then z else d t

omit [Field k] [AddGroup I] in
theorem still_distinct (d : I → k) (inj : Function.Injective d)
    (z : k) (fresh : ∀ i, z ≠ d i) (i : I) : Function.Injective (replace d z i) := by
  intro x y h
  by_cases hx : x = i <;> by_cases hy : y = i
  · exact hx.trans hy.symm
  · simp [replace,hx,hy,fresh] at h
  · simp [replace,hx,hy,(fresh x).symm] at h
  · exact inj (by simpa [replace,hx,hy] using h)

theorem change_one (d : I → k) (z : k) (i s : I) :
    weightedShift (replace d z i) s - weightedShift d s =
      single i (i+s) (z-d i) := by
  ext a b
  by_cases ha : a = i
  · subst a
    by_cases h : i+s = b <;> simp [weightedShift,replace,h]
  · simp [weightedShift,replace,ha,Ne.symm ha]

variable [Fintype I]

theorem shifted_span (D : Set k) (d : I → k) (hd : ∀ i, d i ∈ D)
    (inj : Function.Injective d) (z : k) (hz : z ∈ D) (fresh : ∀ i, z ≠ d i)
    (W : Submodule k (Matrix I I k))
    (hw : ∀ s : I, ∀ u : I → k, (∀ i, u i ∈ D) → Function.Injective u →
      weightedShift u s ∈ W) : W = ⊤ := by
  apply span_units
  intro i j
  let s := -i+j
  have hu (a : I) : replace d z i a ∈ D := by
    by_cases h : a = i
    · simpa [replace,h] using hz
    · simpa [replace,h] using hd a
  have h := W.sub_mem (hw s _ hu (still_distinct d inj z fresh i)) (hw s _ hd inj)
  rw [change_one,show i+s=j by simp [s]] at h
  have q := W.smul_mem (z - d i)⁻¹ h
  rw [smul_single,smul_eq_mul,inv_mul_cancel₀ (sub_ne_zero.mpr (fresh i))] at q
  exact q

end QV.Coprime
