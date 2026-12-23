import SexticMatrix
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MonoidAlgebra.Basic

noncomputable section
namespace QV.Sextic

open MonoidAlgebra

variable {H K M : Type*} [CommMonoid H] [CommRing K]

structure Grade (H : Type*) [CommMonoid H] where
  wt : H → ℕ
  on_one : wt 1 = 0
  on_mul : ∀ a b, wt (a*b) = wt a + wt b

variable (d : Grade H)

def Grade.evaluate (g : H →* K) : H →* K where
  toFun a := if d.wt a = 0 then g a else 0
  map_one' := by simp [d.on_one]
  map_mul' a b := by
    by_cases h : d.wt a = 0 <;> by_cases k : d.wt b = 0 <;>
      simp [d.on_mul, Nat.add_eq_zero_iff, h, k]

def Grade.project (g : H →* K) : MonoidAlgebra ℤ H →+* K :=
  liftNCRingHom (Int.castRingHom K) (d.evaluate g) (fun _ _ => Commute.all _ _)

theorem Grade.see_zero (g : H →* K) (χ : H) (h : d.wt χ = 0) :
    d.project g (single χ 1) = g χ := by
  simp [project, evaluate, h]

theorem Grade.omit_positive (g : H →* K) (χ : H) (h : d.wt χ ≠ 0) :
    d.project g (single χ 1) = 0 := by
  simp [project, evaluate, h]

theorem Grade.zero_coefficients (g : H →* K) (f : MonoidAlgebra ℤ H)
    (h : ∀ χ, d.wt χ = 0 → f.coeff χ = 0) : d.project g f = 0 := by
  classical
  have hs := sum_coeff_single f
  rw [← hs]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have he := Finsupp.mem_support_iff.mp hi
  have hn : d.wt i ≠ 0 := fun hz => he (h i hz)
  simp [project, evaluate, hn]

variable [AddCommGroup M] [Module (MonoidAlgebra ℤ H) M]

theorem Grade.detects_from_orders (g : H →* K) (e : M)
    (order : ∀ f : MonoidAlgebra ℤ H, f • e = 0 →
      ∀ χ, d.wt χ = 0 → f.coeff χ = 0) : Detects (d.project g) e :=
  fun f hf => d.zero_coefficients g f (order f hf)

theorem Grade.infinite (r : H) (h : d.wt r ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    r ^ n ≠ 1 := by
  cases n with
  | zero => contradiction
  | succ n =>
    intro h1
    have h2 := congrArg d.wt h1
    rw [pow_succ, d.on_mul, d.on_one] at h2
    exact h (Nat.add_eq_zero_iff.mp h2).2

theorem Grade.infinite_after_square (r x : H) (h : d.wt r ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    (r * x^2) ^ n ≠ 1 :=
  d.infinite _ (by rw [d.on_mul]; omega) n hn



end QV.Sextic
