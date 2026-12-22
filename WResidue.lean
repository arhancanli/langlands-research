import Mathlib.FieldTheory.Finite.Basic

noncomputable section
namespace QV.Wild

variable {k L : Type*} [Field k] [Fintype k] [Field L] [Algebra k L]

theorem translate_iterate (F : L →+* L) {x y : L} (h : F x = x+y) (hy : F y = y) (n : ℕ) :
    F^[n] x = x + n*y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_mul, map_natCast, h, hy, Nat.cast_succ]
    ring

theorem translate_period (p : ℕ) [CharP L p] (F : L →+* L) {x y : L}
    (h : F x = x+y) (hy : F y = y) (hy' : y ≠ 0) (n : ℕ) :
    F^[n] x = x ↔ p ∣ n := by
  rw [translate_iterate F h hy,add_eq_left,mul_eq_zero,or_iff_left hy',CharP.cast_eq_zero_iff L p]

theorem finite_iterate (x : L) (n : ℕ) :
    (FiniteField.frobeniusAlgHom k L).toRingHom^[n] x = x ^ ((Fintype.card k)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]
    rfl

theorem finite_period (k : Type*) [Field k] [Fintype k] [Algebra k L] [Fintype L] (x : L) :
    (FiniteField.frobeniusAlgHom k L).toRingHom^[Module.finrank k L] x = x := by
  rw [finite_iterate, ← Module.card_eq_pow_finrank (K := k) (V := L)]
  exact FiniteField.pow_card x

theorem orbit_degree [Fintype L] (p : ℕ) [CharP L p] {x : L} {c : k} (hc : c ≠ 0)
    (d : ℕ) (h : x ^ (Fintype.card k ^ d) - x = algebraMap k L c) :
    p ∣ Module.finrank k L := by
  let F := (FiniteField.frobeniusAlgHom k L).toRingHom
  let G : L →+* L := F^d
  have hp (n : ℕ) (z : L) : G^[n] z = F^[d*n] z := by
    simp only [G]
    rw [RingHom.coe_pow, Function.iterate_mul]
  have hG : G x = x + algebraMap k L c := by
    change F^[d] x = _
    rw [finite_iterate, add_comm]
    exact sub_eq_iff_eq_add.mp h
  have hF : F (algebraMap k L c) = algebraMap k L c :=
    (FiniteField.frobeniusAlgHom k L).commutes c
  have hgc : G (algebraMap k L c) = algebraMap k L c := by
    simpa only [G, RingHom.coe_pow] using Function.iterate_fixed hF d
  rw [← translate_period p G hG hgc ((map_ne_zero (algebraMap k L)).2 hc)]
  rw [hp,mul_comm, Function.iterate_mul]
  exact Function.iterate_fixed (finite_period k x) d

end QV.Wild
