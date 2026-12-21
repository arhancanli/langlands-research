import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! The prescribed second unramified twist. A single primitive root
gives distinct weights at the omitted places. -/

namespace QV.Swan
open Finset

variable {a M l : ℕ}

def digits (M : ℕ) (x : Fin a → ℕ) := ∑ i : Fin a, M ^ i.val * x i

theorem digits_step (x : Fin (a+1) → ℕ) :
    digits M x = x 0 + M * digits M (fun i : Fin a => x i.succ) := by
  unfold digits
  rw [Fin.sum_univ_succ, mul_sum]
  simp [pow_succ', mul_assoc]

theorem digits_lt (x : Fin a → ℕ) (hx : ∀ i, x i < M) :
    digits M x < M ^ a := by
  induction a with
  | zero => simp [digits]
  | succ a ih =>
    have hi := ih (fun i => x i.succ) (fun i => hx i.succ)
    have he := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at he
    rw [digits_step, pow_succ']
    have := hx 0
    omega

theorem digits_inj (x y : Fin a → ℕ) (hx : ∀ i, x i < M) (hy : ∀ i, y i < M)
    (h : digits M x = digits M y) : x = y := by
  induction a with
  | zero => ext i; exact Fin.elim0 i
  | succ a ih =>
    rw [digits_step, digits_step] at h
    have h0 := congrArg (fun t => t % M) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx 0), Nat.mod_eq_of_lt (hy 0)] at h0
    rw [h0] at h
    have hi := ih (fun i => x i.succ) (fun i => y i.succ)
      (fun i => hx i.succ) (fun i => hy i.succ)
      (Nat.mul_left_cancel (Nat.zero_lt_of_lt (hx 0)) (Nat.add_left_cancel h))
    funext i
    exact Fin.cases h0 (fun j => congrFun hi j) i

variable {K : Type*} [Field K] {ζ : K}

theorem conductor_phase (ζ : K) (f x : Fin a → ℕ) :
    (∏ i, (ζ ^ (f i * M ^ i.val)) ^ x i) = ζ ^ digits M (fun i => f i * x i) := by
  unfold digits
  simp_rw [← pow_mul, prod_pow_eq_pow_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem identify_conductors (hζ : IsPrimitiveRoot ζ l) (hl : M ^ a < l)
    (f x y : Fin a → ℕ) (hf : ∀ i, 0 < f i)
    (hx : ∀ i, f i * x i < M) (hy : ∀ i, f i * y i < M)
    (h : (∏ i, (ζ ^ (f i * M ^ i.val)) ^ x i) = ∏ i, (ζ ^ (f i * M ^ i.val)) ^ y i) :
    x = y := by
  rw [conductor_phase, conductor_phase] at h
  have hh := hζ.pow_inj (lt_trans (digits_lt _ hx) hl) (lt_trans (digits_lt _ hy) hl) h
  have e := digits_inj _ _ hx hy hh
  funext i
  exact Nat.mul_left_cancel (hf i) (congrFun e i)

theorem rotations_distinct (hζ : IsPrimitiveRoot ζ l) (hl : M ^ a < l) (hM : 1 < M) :
    Function.Injective (fun i : Fin a => ζ ^ (M ^ i.val)) := by
  intro i j h
  have he := hζ.pow_inj (lt_trans (pow_lt_pow_right₀ hM i.isLt) hl)
    (lt_trans (pow_lt_pow_right₀ hM j.isLt) hl) h
  exact Fin.ext ((strictMono_nat_of_lt_succ (f := fun k : ℕ => M^k)
    (fun k => pow_lt_pow_right₀ hM k.lt_succ_self)).injective he)

theorem disjoint_labels (hp : l.Prime) (hζ : IsPrimitiveRoot ζ l) (hl : M ^ a < l)
    (hM : 1 < M) {i j : Fin a} {α β : K} (hb : β ≠ 0) (hr : orderOf (α / β) ≠ l)
    (h : α / ζ^(M^i.val) = β / ζ^(M^j.val)) : i = j := by
  have hn := hζ.ne_zero hp.ne_zero
  have hq : α / β = ζ^(M^i.val) / ζ^(M^j.val) := by
    apply (div_eq_div_iff hb (pow_ne_zero _ hn)).mpr
    rw [mul_comm _ β]
    exact (div_eq_div_iff (pow_ne_zero _ hn) (pow_ne_zero _ hn)).mp h
  have he : (α / β)^l = 1 := by
    rw [hq, div_pow, ← pow_mul, ← pow_mul, mul_comm _ l, mul_comm _ l,
      pow_mul, pow_mul, hζ.pow_eq_one, one_pow, one_pow, div_one]
  have hh := ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one he)).resolve_right hr
  rw [orderOf_eq_one_iff, hq, div_eq_one_iff_eq (pow_ne_zero _ hn)] at hh
  exact rotations_distinct hζ hl hM hh

end QV.Swan
