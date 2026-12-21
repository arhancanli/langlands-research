import PureRelations

noncomputable section
namespace QV.Pure
open Module
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem bracket_sub (T P Q : End k V) (j : ℕ) :
    ((bracket T)^[j]) (P-Q) = ((bracket T)^[j]) P - ((bracket T)^[j]) Q := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply',ih,bracket,mul_sub,sub_mul]
    abel

theorem bracket_power (T Q : End k V) (j n : ℕ) :
    ((bracket T)^[j]) (Q*T^n) = ((bracket T)^[j]) Q * T^n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply',ih,bracket,sub_mul,mul_assoc]
    rw [← pow_succ, ← pow_succ']

theorem order_monotone (T P : End k V) {d m : ℕ}
    (h : ((bracket T)^[d]) P = 0) (hdm : d ≤ m) :
    ((bracket T)^[m]) P = 0 := by
  induction hdm with
  | refl => exact h
  | step _ ih =>
    rw [Function.iterate_succ_apply',ih,bracket,mul_zero,zero_mul,sub_zero]

theorem factor_power (T Q : End k V) {c : ℕ}
    (h : ((bracket T)^[c+1]) Q = 0) :
    ∃ Q', Q * T^(c+1) = T * Q' ∧ ((bracket T)^[c+1]) Q' = 0 := by
  induction c generalizing Q with
  | zero =>
    refine ⟨Q, ?_, h⟩
    rw [pow_one]
    exact (sub_eq_zero.mp (show T*Q-Q*T=0 from h)).symm
  | succ c ih =>
    have hh := h
    rw [Function.iterate_succ_apply] at hh
    obtain ⟨P,hP,hP'⟩ := ih _ hh
    refine ⟨Q*T^(c+1)-P,?_,?_⟩
    · rw [mul_sub, ← hP,bracket,sub_mul, ← mul_assoc, sub_sub_cancel, mul_assoc Q,
        ← pow_succ']
    · rw [bracket_sub,bracket_power,h,order_monotone T P hP' (Nat.le_succ _),
        zero_mul, sub_zero]

theorem relation_quadratic {ι : Type*} [Fintype ι] {T S : End k V}
    {pair : V → V → k}
    (hadj : ∀ a b, pair (T a) b = pair a (S b))
    (hzero : ∀ a, pair a 0 = 0) (hl : ∀ a, pair 0 a = 0)
    (hdef : ∀ a, pair a a = 0 → a = 0) (hcomm : S*T=T*S)
    (A B : ι → End k V) (m : ℕ) (hs : ∑ i, A i * T * B i = 1)
    (hB : ∀ i, ((bracket T)^[3*m] (B i)) = 0)
    {u : V} (hu : T u = 0) : u = 0 :=
  finite_relations A B (normal_nilpotent hadj hzero hl hdef hcomm) hs
    (fun i => ⟨3*m,hB i⟩) hu

end QV.Pure
