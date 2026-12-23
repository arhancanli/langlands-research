import Mathlib.FieldTheory.Finite.Basic

noncomputable section
namespace QV.Twists

variable {k : Type*} [Field k] {p d e : ℕ}

/-- An e-th root fixed by Frobenius kills the d-th power when ed=p−1. -/
theorem frobenius_fixed (h : e*d+1=p) {x a : k} (hx : x≠0) (he : x^e=a) :
    x^p=x ↔ a^d=1 := by
  rw [← h,pow_succ,pow_mul,he]
  exact ⟨fun hz => mul_right_cancel₀ hx (hz.trans (one_mul x).symm),
    fun hz => by rw [hz,one_mul]⟩

theorem frobenius_ratio (h : e*d+1=p) {x a b : k} (hx : x≠0) (hb : b≠0)
    (he : x^e=a/b) (hm : x^p≠x) : a^d ≠ b^d := by
  intro eq
  apply hm
  rw [frobenius_fixed h hx he,div_pow,eq,div_self (pow_ne_zero _ hb)]

theorem frobenius_test {I : Type*} (h : e*d+1=p) {x t : k} (hx : x≠0)
    (ht : x^e=t) (hf : x^p=x) (a : I → k) (ha : ∀ i, a i≠0)
    (hs : ∀ i j, i≠j → ∃ y : k, y≠0 ∧ y^e=a i / a j ∧ y^p≠y) :
    t^d = 1 ∧ Function.Injective (fun i => a i^d) := by
  refine ⟨(frobenius_fixed h hx ht).mp hf,?_⟩
  intro i j eq
  by_contra hn
  obtain ⟨y,hy,he,hp⟩ := hs i j hn
  exact frobenius_ratio h hy (ha j) he hp eq

theorem raise_coprime {G : Type*} [Monoid G] {x : G}
    (hp : x^p = 1) (hd : x^d = 1) (hg : d.Coprime p) : x = 1 := by
  rw [← pow_one x, ← show Nat.gcd d p=1 from hg]
  exact pow_gcd_eq_one.mpr ⟨hd,hp⟩

theorem no_short_period {G : Type*} [Monoid G] {x : G} {m : ℕ}
    (hp : Nat.Prime p) (h : x^p=1) (hn : x≠1)
    (hm : 0<m) (hlt : m<p) : x^m≠1 := by
  intro he
  exact hn (raise_coprime h he (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hm hlt)).symm)

end QV.Twists
