import SpinPower
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace QV.Spin

variable {K : Type*} [Field K] {G : Type*} {s t : Multiset G} {u : G → K}

def matchWeight (u : G → K) (s t : Multiset G) (f : G → K) (k : ℕ) : Prop :=
  (s.map (fun x => u x ^ k * f x)).sum = (t.map (fun x => u x ^ k * f x)).sum

theorem subtract_root (b : G) {f : G → K} {k : ℕ}
    (h1 : matchWeight u s t f k) (h2 : matchWeight u s t f (k+1)) :
    matchWeight u s t (fun x => (u x - u b) * f x) k := by
  have eq : (fun x => u x ^ k * ((u x - u b) * f x)) =
      (fun x => u x ^ (k+1) * f x - u b * (u x ^ k * f x)) := by
    funext x
    ring
  unfold matchWeight at *
  rw [eq, Multiset.sum_map_sub, Multiset.sum_map_sub, Multiset.sum_map_mul_left,
    Multiset.sum_map_mul_left, h1, h2]

theorem separate [DecidableEq G] (hu : Function.Injective u) (a : G)
    (q : Finset G) (ha : a ∉ q) {N : ℕ}
    (h : ∀ k : ℕ, 0 < k → k ≤ N →
      (s.map (fun x => u x ^ k)).sum = (t.map (fun x => u x ^ k)).sum) :
    ∃ f : G → K, f a ≠ 0 ∧ (∀ b ∈ q, f b = 0) ∧
      ∀ k : ℕ, 0 < k → k+q.card ≤ N → matchWeight u s t f k := by
  induction q using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, one_ne_zero, by simp, ?_⟩
    intro k hk hn
    simpa [matchWeight] using h k hk (by simpa using hn)
  | @insert b q hb ih =>
    rw [Finset.mem_insert, not_or] at ha
    obtain ⟨f, hf, hq, hw⟩ := ih ha.2
    refine ⟨fun x => (u x-u b)*f x, mul_ne_zero (sub_ne_zero.mpr (hu.ne ha.1)) hf, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hxb
      · simp
      simp [hq x hxb]
    intro k hk hn
    rw [Finset.card_insert_of_notMem hb] at hn
    exact subtract_root b (hw k hk (by omega)) (hw (k+1) (by omega) (by omega))

variable [CharZero K]

theorem moments_determine (hu : Function.Injective u) (hz : ∀ a, u a ≠ 0)
    (h : ∀ k : ℕ, 0 < k → k ≤ s.card+t.card →
      (s.map (fun x => u x ^ k)).sum = (t.map (fun x => u x ^ k)).sum) :
    s = t := by
  classical
  apply Multiset.ext'
  intro a
  let r := s.toFinset ∪ t.toFinset
  by_cases ha : a ∈ r
  · have hn : r.card ≤ s.card+t.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add
        (Multiset.toFinset_card_le _) (Multiset.toFinset_card_le _))
    obtain ⟨f,hf,hq,hw⟩ := separate hu a (r.erase a) (Finset.notMem_erase _ _) h
    have he := hw 1 (by decide) (by
      rw [Nat.add_comm, Finset.card_erase_add_one ha]
      exact hn)
    let g := fun x => u x ^ 1 * f x
    have hg : ∀ x ≠ a, x ∈ r → g x = 0 := by
      intro x hx hr
      simp [g,hq x (Finset.mem_erase.mpr ⟨hx,hr⟩)]
    change (s.map g).sum = (t.map g).sum at he
    rw [Multiset.sum_map_eq_nsmul_single a (fun x hx hs =>
          hg x hx (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hs))),
        Multiset.sum_map_eq_nsmul_single a (fun x hx ht =>
          hg x hx (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ht))),
        nsmul_eq_mul, nsmul_eq_mul] at he
    have hnz : g a ≠ 0 := mul_ne_zero (pow_ne_zero _ (hz _)) hf
    exact Nat.cast_inj.mp (mul_right_cancel₀ hnz he)
  · simp only [r, Finset.mem_union, Multiset.mem_toFinset, not_or] at ha
    rw [Multiset.count_eq_zero_of_notMem ha.1, Multiset.count_eq_zero_of_notMem ha.2]

theorem split_test {s t : Multiset Kˣ} {c : Kˣ} {d n : ℕ}
    (hn : 1 < n) (hd : d.Coprime n)
    (hs : ∀ x ∈ s, x^n = c) (ht : ∀ x ∈ t, x^n = c)
    (h : ∀ k : ℕ, 0 < k → k ≤ s.card+t.card →
      (s.map (fun x : Kˣ => (x:K) ^ (d*k))).sum = (t.map (fun x : Kˣ => (x:K) ^ (d*k))).sum) :
    s = t := by
  apply recover hn hd hs ht
  apply moments_determine (u := fun x : Kˣ => (x : K)) Units.val_injective Units.ne_zero
  intro k hk hn
  simp only [raise, Multiset.card_map] at hn
  simpa only [raise, Multiset.map_map, Function.comp_def, Units.val_pow_eq_pow_val, pow_mul]
    using h k hk hn

end QV.Spin
