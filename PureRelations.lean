import PureSupport

noncomputable section
namespace QV.Pure
open Module
variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    {T S : End k V} {u : V}

def bracket (T : End k V) (B : End k V) := T*B - B*T

theorem bracket_at_zero (B : End k V) (hu : T u = 0) (j : ℕ) :
    ((bracket T)^[j] B) u = (T^j) (B u) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', bracket, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.mul_apply,hu,map_zero,sub_zero,ih,pow_succ',
      Module.End.mul_apply]

theorem kernel_reduce (hk : ∀ v, T (T v) = 0 → T v = 0)
    {n : ℕ} (hp : (T^n) u = 0) : T u = 0 := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hp
    rw [hp,map_zero]
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply] at hp
    exact hk u (ih hp)

theorem normal_kernel {pair : V → V → k}
    (hadj : ∀ a b, pair (T a) b = pair a (S b))
    (hl : ∀ a, pair 0 a = 0) (hdef : ∀ a, pair a a = 0 → a = 0)
    (hcomm : S*T=T*S)
    (h : T u = 0) : S u = 0 := by
  have he : T (S u) = 0 := by
    rw [← Module.End.mul_apply, ← hcomm, Module.End.mul_apply,h,map_zero]
  apply hdef
  have hh := hadj (S u) u
  rw [he] at hh
  exact hh.symm.trans (hl u)

theorem normal_nilpotent {pair : V → V → k}
    (hadj : ∀ a b, pair (T a) b = pair a (S b))
    (hzero : ∀ a, pair a 0 = 0) (hl : ∀ a, pair 0 a = 0)
    (hdef : ∀ a, pair a a = 0 → a = 0) (hcomm : S*T=T*S)
    (v : V) (h : T (T v) = 0) : T v = 0 := by
  apply hdef
  rw [hadj,normal_kernel hadj hl hdef hcomm h,hzero]

theorem finite_relations [Fintype ι] (A B : ι → End k V)
    (hk : ∀ v, T (T v) = 0 → T v = 0)
    (hs : ∑ i, A i * T * B i = 1)
    (hB : ∀ i, ∃ d, ((bracket T)^[d] (B i)) = 0)
    (hu : T u = 0) : u = 0 := by
  have hz (i : ι) : T (B i u) = 0 := by
    obtain ⟨d,hd⟩ := hB i
    apply kernel_reduce (n:=d) hk
    rw [← bracket_at_zero _ hu, hd, LinearMap.zero_apply]
  have hp := congrArg (fun f : End k V => f u) hs
  simp only [LinearMap.sum_apply,Module.End.mul_apply, hz,map_zero,Finset.sum_const_zero,
    Module.End.one_apply] at hp
  exact hp.symm

end QV.Pure
