import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Field.Basic

/-! The obstruction example on three middle coordinates. -/
namespace QV.Spectrum
namespace Klein
abbrev H := Bool × Bool

def parity (h : H) (i : Fin 3) : Bool :=
  if i = 0 then h.1 else if i = 1 then h.2 else xor h.1 h.2

def op (g h : H) : H := (xor g.1 h.1, xor g.2 h.2)

theorem parity_mul (g h : H) (i : Fin 3) :
    parity (op g h) i = xor (parity g i) (parity h i) := by
  revert g h i
  decide

theorem each_has_fixed (h : H) : ∃ i : Fin 3, parity h i = false := by
  revert h
  decide

theorem none_fixed (i : Fin 3) : ∃ h : H, parity h i = true := by
  revert i
  decide

variable {K : Type*} [Field K]

def sign (h : H) (i : Fin 3) : K := if parity h i then -1 else 1

theorem sign_mul (g h : H) (i : Fin 3) :
    sign (K := K) (op g h) i = sign g i * sign h i := by
  simp only [sign, parity_mul]
  cases parity g i <;> cases parity h i <;> simp

theorem det_one (h : H) :
    sign (K := K) h 0 * sign h 1 * sign h 2 = 1 := by
  rcases h with ⟨a,b⟩
  cases a <;> cases b <;> simp [sign, parity]

def act (h : H) (x : Fin 3 → K) (i : Fin 3) := sign h i * x i

theorem local_fixed (h : H) : ∃ x : Fin 3 → K, x ≠ 0 ∧ act h x = x := by
  obtain ⟨i, hi⟩ := each_has_fixed h
  refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
  · intro h0
    simpa using congrFun h0 i
  funext j
  by_cases hj : j = i
  · subst j
    simp [act, sign, hi]
  simp [act, hj]

theorem global_vanish (two : (2 : K) ≠ 0) (x : Fin 3 → K)
    (hx : ∀ h, act h x = x) : x = 0 := by
  funext i
  obtain ⟨h, hi⟩ := none_fixed i
  have hxi : -x i = x i := by simpa [act, sign, hi] using congrFun (hx h) i
  have hz : (2 : K) * x i = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact hxi
  exact (mul_eq_zero.mp hz).resolve_left two

end Klein
end QV.Spectrum
