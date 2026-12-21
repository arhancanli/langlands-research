import SwanEquation
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Two cleared equations recover the local normalized Euler polynomials
and Swan conductors at *all* places, not only their aggregate at each prime.
The finite extension degrees are built into both the powers and phases. -/

noncomputable section
namespace QV.Swan

open Polynomial Finset
variable {ι K : Type*} [Field K] {a M l : ℕ}

def gather (s : ι → Finset (Fin a)) (P : Fin a → K[X]) (j : ι) := ∏ i ∈ s j, P i
def weight (s : ι → Finset (Fin a)) (f x : Fin a → ℕ) (j : ι) := ∑ i ∈ s j, f i * x i
def localPolys (f : Fin a → ℕ) (P : Fin a → K[X]) (i : Fin a) := expand K (f i) (P i)
def shiftPolys (M : ℕ) (ζ : K) (P : Fin a → K[X]) (i : Fin a) :=
  rotatePoly (ζ ^ M ^ i.val) (P i)
def phase (M : ℕ) (ζ : K) (f x : Fin a → ℕ) : K := ∏ i, (ζ ^ (f i * M^i.val))^x i

theorem digit_bound (s : ι → Finset (Fin a)) (cover : ∀ i, ∃ j, i ∈ s j)
    (f x : Fin a → ℕ) (h : ∀ j, weight s f x j < M) (i : Fin a) : f i * x i < M := by
  obtain ⟨j,hj⟩ := cover i
  exact lt_of_le_of_lt (single_le_sum (f := fun i => f i * x i) (fun _ _ => Nat.zero_le _) hj) (h j)

theorem gather_normalized (s : ι → Finset (Fin a)) {P : Fin a → K[X]}
    (h : ∀ i, (P i).coeff 0 = 1) : ∀ j, (gather s P j).coeff 0 = 1 := by
  intro j
  unfold gather
  rw [coeff_zero_prod]
  exact prod_eq_one fun i _ => h i

theorem shift_normalized (M : ℕ) (ζ : K) {P : Fin a → K[X]}
    (h : ∀ i, (P i).coeff 0 = 1) : ∀ i, (shiftPolys M ζ P i).coeff 0 = 1 := by
  intro i
  simp only [shiftPolys, rotatePoly, comp_C_mul_X_coeff, h, pow_zero, mul_one]

theorem local_normalized {f : Fin a → ℕ} (hf : ∀ i, 0 < f i) {P : Fin a → K[X]}
    (h : ∀ i, (P i).coeff 0 = 1) : ∀ i, (localPolys f P i).coeff 0 = 1 := by
  intro i
  simpa [localPolys,h] using coeff_expand_mul (hf i) (P i) 0

theorem phase_ne {ζ : K} (hz : ζ ≠ 0) (f x : Fin a → ℕ) : phase M ζ f x ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (pow_ne_zero _ hz)

variable [Fintype ι] [CharZero K] [IsAlgClosed K]

theorem two_equations (p : ι → ℕ) (hp : ∀ j, (p j).Prime) (hi : Function.Injective p)
    (s : ι → Finset (Fin a)) (cover : ∀ i, ∃ j, i ∈ s j)
    (f x y : Fin a → ℕ) (hf : ∀ i, 0 < f i) (hM : 1 < M)
    (hx : ∀ j, weight s f x j < M)
    (P Q : Fin a → K[X]) (hu : ∀ i, (P i).coeff 0 = 1) (hv : ∀ i, (Q i).coeff 0 = 1)
    {ζ c : K} (hc : c ≠ 0) (hl : l.Prime) (hζ : IsPrimitiveRoot ζ l) (hlM : M^a < l)
    (hr : ∀ j α β, Polynomial.eval α (gather s (localPolys f P) j) = 0 →
      Polynomial.eval β (gather s (localPolys f P) j) = 0 → orderOf (α / β) ≠ l)
    (h₀ : equation p (gather s (localPolys f P)) (gather s (localPolys f Q))
      (weight s f x) (weight s f y) c)
    (h₁ : equation p (gather s (shiftPolys M ζ (localPolys f P)))
      (gather s (shiftPolys M ζ (localPolys f Q))) (weight s f x) (weight s f y)
      (c * phase M ζ f y / phase M ζ f x)) :
    x = y ∧ P = Q ∧ c = 1 := by
  have hz := hζ.ne_zero hl.ne_zero
  have hu' := local_normalized hf hu
  have hv' := local_normalized hf hv
  obtain ⟨hw,hpq,he⟩ := separate_equation p hp hi _ _ (gather_normalized s hu')
    (gather_normalized s hv') _ _ hc h₀
  have hc' : c * phase M ζ f y / phase M ζ f x ≠ 0 :=
    div_ne_zero (mul_ne_zero hc (phase_ne hz _ _)) (phase_ne hz _ _)
  obtain ⟨_,hpq',hph⟩ := separate_equation p hp hi _ _
    (gather_normalized s (shift_normalized M ζ hu'))
    (gather_normalized s (shift_normalized M ζ hv')) _ _ hc' h₁
  rw [he, one_mul, div_eq_one_iff_eq (phase_ne hz _ _)] at hph
  have hy : ∀ j, weight s f y j < M := by rw [← hw]; exact hx
  refine ⟨identify_conductors hζ hlM f x y hf (digit_bound s cover f x hx)
    (digit_bound s cover f y hy) hph.symm, ?_, he⟩
  funext i
  obtain ⟨j,hj⟩ := cover i
  apply expand_injective (hf i)
  exact identify_polynomials hl hζ hlM hM (s j) (localPolys f P) (localPolys f Q)
    (fun k _ => hu' k) (fun k _ => hv' k) (congrFun hpq j) (hr j) (congrFun hpq' j) i hj

end QV.Swan
