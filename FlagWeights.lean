import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Ring

/-! The test on a line preserved by a nilpotent element in an sl₂ triple.
Only nilpotence along the one vector will be needed. -/
noncomputable section
namespace QV.FlagTrace
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem moved_weight (H F : End K V)
    (hF : ∀ v, H (F v) = F (H v) - (2 : K) • F v)
    (x : V) (u : K) (hu : H x = u • x) (n : ℕ) :
    H ((F ^ n) x) = (u - 2 * n) • ((F ^ n) x) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ', End.mul_apply, hF, ih, map_smul, ← sub_smul]
    congr 1
    push_cast
    ring

theorem raise_lower (H E F : End K V)
    (hF : ∀ v, H (F v) = F (H v) - (2 : K) • F v)
    (hEF : ∀ v, E (F v) = F (E v) + H v)
    (x : V) (u : K) (hu : H x = u • x) (he : E x = 0) (n : ℕ) :
    E ((F ^ (n+1)) x) = ((n + 1 : K) * (u - n)) • ((F ^ n) x) := by
  induction n with
  | zero => simp [hEF, hu, he]
  | succ n ih =>
    rw [pow_succ' F (n+1), End.mul_apply, hEF, ih, map_smul,
      moved_weight H F hF x u hu, pow_succ' F n, End.mul_apply, ← add_smul]
    congr 1
    push_cast
    ring

theorem last_weight [CharZero K] (H E F : End K V)
    (hF : ∀ v, H (F v) = F (H v) - (2 : K) • F v)
    (hEF : ∀ v, E (F v) = F (E v) + H v)
    (x : V) (u : K) (hu : H x = u • x) (he : E x = 0)
    (n : ℕ) (hlast : (F ^ n) x ≠ 0) (hz : (F ^ (n+1)) x = 0) :
    u = n := by
  have h := raise_lower H E F hF hEF x u hu he n
  rw [hz, map_zero, eq_comm, smul_eq_zero, mul_eq_zero] at h
  have hn : (n + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact sub_eq_zero.mp ((h.resolve_right hlast).resolve_left hn)

/-- A highest line has a nonnegative integral weight. In the equality
case the opposite nilpotent kills it as well. -/
theorem highest_line [CharZero K] (H E F : End K V)
    (hF : ∀ v, H (F v) = F (H v) - (2 : K) • F v)
    (hEF : ∀ v, E (F v) = F (E v) + H v)
    (x : V) (u : K) (hu : H x = u • x) (he : E x = 0)
    (hx : x ≠ 0) (hfin : ∃ i : ℕ, (F ^ i) x = 0) :
    (∃ n : ℕ, u = n) ∧ (u = 0 ↔ F x = 0) := by
  classical
  have hpos : Nat.find hfin ≠ 0 := by
    intro e
    have hz := Nat.find_spec hfin
    rw [e, pow_zero, End.one_apply] at hz
    exact hx hz
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hz := Nat.find_spec hfin
  rw [hn] at hz
  have hlast : (F ^ n) x ≠ 0 := Nat.find_min hfin (by rw [hn]; exact Nat.lt_succ_self n)
  have hw := last_weight H E F hF hEF x u hu he n hlast hz
  refine ⟨⟨n, hw⟩, ?_, ?_⟩
  · intro hu0
    have e : n = 0 := by exact_mod_cast hw.symm.trans hu0
    simpa [e] using hz
  · intro hf
    have h := last_weight H E F hF hEF x u hu he 0 (by simpa using hx)
      (by simpa using hf)
    simpa using h

end QV.FlagTrace
