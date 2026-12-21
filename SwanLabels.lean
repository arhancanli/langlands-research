import SwanDigits
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Coprime.Lemmas

/-! Separate all local factors from two polynomial identities. The proof
works with coprimality rather than enumerating the repeated roots. -/

noncomputable section
namespace QV.Swan
open Polynomial Finset

variable {K : Type*} [Field K] {a l M : ℕ} {ζ : K}

theorem normalized_associates {P Q : K[X]} (hp : P.coeff 0 = 1)
    (hq : Q.coeff 0 = 1) (he : Associated P Q) : P = Q := by
  obtain ⟨u, hu⟩ := he
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hc] at hu
  have ee := congrArg (fun g : K[X] => g.coeff 0) hu
  have h1 : c = 1 := by simpa [hp,hq] using ee
  simpa [h1] using hu

theorem divide_own {ι : Type*} {s : Finset ι} (P Q : ι → K[X])
    (h : (∏ i ∈ s, P i) = ∏ i ∈ s, Q i)
    {i : ι} (hi : i ∈ s) (hc : ∀ j ∈ s, j ≠ i → IsCoprime (P i) (Q j)) :
    P i ∣ Q i := by
  classical
  have hbig : P i ∣ ∏ j ∈ s, Q j := h ▸ dvd_prod_of_mem P hi
  rw [← prod_erase_mul _ Q hi] at hbig
  apply IsCoprime.dvd_of_dvd_mul_left _ hbig
  apply IsCoprime.prod_right
  intro j hj
  exact hc j (mem_erase.mp hj).2 (mem_erase.mp hj).1

def rotatePoly (z : K) (P : K[X]) := P.comp (C z * X)

theorem rotate_inj {z : K} (hz : z ≠ 0) : Function.Injective (rotatePoly z) := by
  intro P Q e
  ext k
  have h := congrArg (fun R : K[X] => R.coeff k) e
  simp only [rotatePoly, comp_C_mul_X_coeff] at h
  exact mul_right_cancel₀ (pow_ne_zero _ hz) h

theorem prod_root {ι : Type*} {s : Finset ι} {P : ι → K[X]} {i : ι} (hi : i ∈ s)
    {z : K} (he : (P i).eval z = 0) : Polynomial.eval z (∏ j ∈ s, P j) = 0 := by
  obtain ⟨Q,hQ⟩ := dvd_prod_of_mem P hi
  rw [hQ, eval_mul, he, zero_mul]

variable [IsAlgClosed K]

theorem cross_coprime (hp : l.Prime) (hζ : IsPrimitiveRoot ζ l) (hl : M ^ a < l)
    (hM : 1 < M) (s : Finset (Fin a)) (P Q : Fin a → K[X])
    (hq : ∀ i ∈ s, (Q i).coeff 0 = 1)
    (he : (∏ i ∈ s, P i) = ∏ i ∈ s, Q i)
    (hr : ∀ α β : K, Polynomial.eval α (∏ i ∈ s, P i) = 0 →
       Polynomial.eval β (∏ i ∈ s, P i) = 0 → orderOf (α/β) ≠ l)
    {i j : Fin a} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    IsCoprime (rotatePoly (ζ^(M^i.val)) (P i)) (rotatePoly (ζ^(M^j.val)) (Q j)) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro z
  by_contra! h
  have ha : ∀ T : K[X], aeval z T = T.eval z := fun _ => rfl
  simp only [rotatePoly, ha, eval_comp, eval_mul, eval_C, eval_X] at h
  let α := ζ^(M^i.val)*z
  let β := ζ^(M^j.val)*z
  have e₁ : (P i).eval α = 0 := h.1
  have e₂ : (Q j).eval β = 0 := h.2
  have hb : β ≠ 0 := by
    intro hb
    rw [hb, ← coeff_zero_eq_eval_zero, hq j hj] at e₂
    exact one_ne_zero e₂
  have hh := hr α β (prod_root hi e₁) (he.symm ▸ prod_root hj e₂)
  apply hne
  apply disjoint_labels hp hζ hl hM hb hh
  dsimp [α, β]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (hζ.ne_zero hp.ne_zero)),
      mul_div_cancel_left₀ _ (pow_ne_zero _ (hζ.ne_zero hp.ne_zero))]

theorem identify_polynomials (hp : l.Prime) (hζ : IsPrimitiveRoot ζ l) (hl : M ^ a < l)
    (hM : 1 < M) (s : Finset (Fin a)) (P Q : Fin a → K[X])
    (hp' : ∀ i ∈ s, (P i).coeff 0 = 1) (hq : ∀ i ∈ s, (Q i).coeff 0 = 1)
    (he : (∏ i ∈ s, P i) = ∏ i ∈ s, Q i)
    (hr : ∀ α β : K, Polynomial.eval α (∏ i ∈ s, P i) = 0 →
       Polynomial.eval β (∏ i ∈ s, P i) = 0 → orderOf (α/β) ≠ l)
    (hshift : (∏ i ∈ s, rotatePoly (ζ^(M^i.val)) (P i)) =
      ∏ i ∈ s, rotatePoly (ζ^(M^i.val)) (Q i)) :
    ∀ i ∈ s, P i = Q i := by
  intro i hi
  let P' := fun i : Fin a => rotatePoly (ζ^(M^i.val)) (P i)
  let Q' := fun i : Fin a => rotatePoly (ζ^(M^i.val)) (Q i)
  have hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (P' i) (Q' j) :=
    fun _ h₁ _ h₂ => cross_coprime hp hζ hl hM s P Q hq he hr h₁ h₂
  have h₁ := divide_own P' Q' hshift hi fun j hj hj' => hc i hi j hj hj'.symm
  have h₂ := divide_own Q' P' hshift.symm hi fun j hj hj' => (hc j hj i hi hj').symm
  apply rotate_inj (pow_ne_zero (M^i.val) (hζ.ne_zero hp.ne_zero))
  exact normalized_associates (by simp only [rotatePoly,comp_C_mul_X_coeff,hp' i hi,pow_zero,mul_one])
    (by simp only [rotatePoly,comp_C_mul_X_coeff,hq i hi,pow_zero,mul_one]) (associated_of_dvd_dvd h₁ h₂)

end QV.Swan
