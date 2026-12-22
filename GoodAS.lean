import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.CharP.Lemmas

noncomputable section
namespace QV.Good

open Polynomial
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable {p : ℕ} [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] in
/-- A polynomial with nonzero constant derivative is surjective
on geometric points. Only a p-th power perturbation is needed. -/
theorem poly_solve [IsAlgClosed k] (Q : k[X]) (b : k) :
    ∃ t, t - (Q.eval t)^p = b := by
  have nc : (X - Q^p - C b).degree ≠ 0 := by
    intro e
    have h := derivative_of_natDegree_zero (natDegree_eq_of_degree_eq_some e)
    simp [derivative_pow] at h
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ nc
  exact ⟨t, by simpa [IsRoot, sub_eq_zero] using ht⟩

variable (F : V →+ V)

def ASim := (AddMonoidHom.id V - F).range

def initial (k : Type*) [Field k] [Module k V] (v : V) (n : ℕ) : Submodule k V :=
  Submodule.span k {x | ∃ j : ℕ, j < n ∧ F^[j] v = x}

theorem dependence [IsNoetherian k V] (v : V) :
    ∃ n : ℕ, F^[n] v ∈ initial F k v n := by
  let W : ℕ →o Submodule k V :=
    ⟨initial F k v, fun _ _ h => Submodule.span_mono (by
      rintro x ⟨j,hj,rfl⟩
      exact ⟨j, lt_of_lt_of_le hj h, rfl⟩)⟩
  obtain ⟨n, h⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian k V) W
  refine ⟨n, ?_⟩
  change F^[n] v ∈ W n
  rw [h (n+1) (Nat.le_succ _)]
  exact Submodule.subset_span ⟨n, Nat.lt_succ_self _, rfl⟩

theorem AS_step (x : V) : x - F x ∈ ASim F := ⟨x, rfl⟩

theorem AS_iterate (x : V) (d : ℕ) : x - F^[d] x ∈ ASim F := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ← sub_add_sub_cancel x (F^[d] x)]
    exact (ASim F).add_mem ih (AS_step F _)

variable (semilinear : ∀ (a : k) (x : V), F (a • x) = (a^p) • F x)
include semilinear

omit [Fact p.Prime] [CharP k p] in
theorem AS_orbit (v : V) (a : k) (n j : ℕ) (hj : j < n) :
    ∃ Q : k[X], ∀ t : k,
      (a*t) • F^[j] v - (Q.eval t)^p • F^[n] v ∈ ASim F := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · refine ⟨C a * X, fun t => ?_⟩
      simpa [semilinear, Function.iterate_succ_apply'] using
        AS_step F ((a*t) • F^[j] v)
    · obtain ⟨Q, hQ⟩ := ih lt
      refine ⟨Q^p, fun t => ?_⟩
      have h := (ASim F).add_mem (hQ t) (AS_step F ((Q.eval t)^p • F^[n] v))
      rw [sub_add_sub_cancel, semilinear] at h
      simpa [Function.iterate_succ_apply'] using h

theorem AS_initial (v : V) (n : ℕ) {x : V} (hx : x ∈ initial F k v n) :
    ∀ a : k, ∃ Q : k[X], ∀ t : k,
      (a*t) • x - (Q.eval t)^p • F^[n] v ∈ ASim F := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨j,hj,rfl⟩ := h
    exact fun a => AS_orbit F semilinear v a n j hj
  | zero =>
    intro a
    exact ⟨0, fun t => by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩
  | add x y _ _ ihx ihy =>
    intro a
    obtain ⟨P,hP⟩ := ihx a
    obtain ⟨Q,hQ⟩ := ihy a
    refine ⟨P+Q, fun t => ?_⟩
    rw [eval_add, add_pow_char, add_smul, smul_add, add_sub_add_comm]
    exact (ASim F).add_mem (hP t) (hQ t)
  | smul r x _ ih =>
    intro a
    obtain ⟨Q,hQ⟩ := ih (a*r)
    exact ⟨Q, fun t => by rw [← mul_smul, mul_right_comm]; exact hQ t⟩

theorem artin_schreier_surjective [IsNoetherian k V] [IsAlgClosed k] :
    Function.Surjective (fun x : V => x - F x) := by
  intro v
  obtain ⟨n, hn⟩ := dependence (k := k) F v
  obtain ⟨Q,hQ⟩ := AS_initial F semilinear v n hn 1
  obtain ⟨t,ht⟩ := poly_solve (p := p) Q 1
  have h := hQ t
  rw [one_mul, ← sub_smul, ht, one_smul] at h
  have hy := (ASim F).add_mem (AS_iterate F v n) h
  rw [sub_add_cancel] at hy
  exact hy

end QV.Good
