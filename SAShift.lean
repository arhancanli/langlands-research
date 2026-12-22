import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-! A single finite recurrence controls the translated and restricted
sequence even if the original operator does not act on the target. -/
noncomputable section
open Finset Polynomial
namespace QV.Simul
variable {R M N P : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P]

def recurrence (d : ℕ) (c : ℕ → R) (z : ℕ → M) : Prop :=
    ∀ j : ℕ, z (j+d) = ∑ i ∈ range d, c i • z (j+i)

def shift : Module.End R (ℕ → M) where
  toFun z j := z (j+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_pow (n : ℕ) (z : ℕ → M) (j : ℕ) :
    ((shift (R := R) ^ n) z) j = z (j+n) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    change ((shift (R := R)^n) z) (j+1) = _
    rw [ih,Nat.add_right_comm, Nat.add_assoc]

theorem shift_seed (T : Module.End R M) (Q : M →ₗ[R] N) (v : M) (j : ℕ) :
    ((shift (R := R)^j) (fun i => Q ((T^i) v))) 0 = Q ((T^j) v) := by
  rw [shift_pow,zero_add]

theorem finite_recurrence [Module.Finite R M] (T : Module.End R M) :
    ∃ (d : ℕ) (c : ℕ → R), ∀ v : M, recurrence d c (fun i => (T^i) v) := by
  obtain ⟨p,hp,he⟩ := LinearMap.exists_monic_and_aeval_eq_zero R T
  rw [aeval_eq_sum_range,sum_range_succ,hp.coeff_natDegree,one_smul] at he
  have ht : T ^ p.natDegree = ∑ i ∈ range p.natDegree, (-p.coeff i) • T^i := by
    simp only [neg_smul,sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)
  refine ⟨p.natDegree,fun i => -p.coeff i,fun v j => ?_⟩
  dsimp only
  rw [pow_add,ht,mul_sum,LinearMap.sum_apply]
  simp only [Module.End.mul_apply, LinearMap.smul_apply,map_smul,pow_add]

variable {c : ℕ → R} {d : ℕ} {z w : ℕ → M}

theorem recurrence_post (h : recurrence d c z) (f : M →ₗ[R] N) :
    recurrence d c (fun i => f (z i)) := by
  intro j
  simp only [h j,map_sum,map_smul]

theorem output_recurrence [Module.Finite R M] (T : Module.End R M) (Q : M →ₗ[R] N) :
    ∃ (d : ℕ) (c : ℕ → R), ∀ v : M, recurrence d c (fun i => Q ((T^i) v)) := by
  obtain ⟨d,c,h⟩ := finite_recurrence T
  exact ⟨d,c,fun v => recurrence_post (h v) Q⟩

theorem recurrence_translate (h : recurrence d c z) (n : ℕ) :
    recurrence d c ((shift (R := R)^n) z) := by
  intro j
  simp only [shift_pow]
  simpa only [Nat.add_right_comm j _ n] using h (j+n)

theorem recurrence_agree (hz : recurrence d c z) (hw : recurrence d c w)
    (h : ∀ i < d, z i = w i) : z = w := by
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < d
    · exact h i hi
    have he := Nat.sub_add_cancel (Nat.le_of_not_lt hi)
    calc z i = ∑ j ∈ range d, c j • z (i-d+j) := by rw [← hz (i-d),he]
         _ = ∑ j ∈ range d, c j • w (i-d+j) := by
           refine sum_congr rfl fun j hj => ?_
           have := mem_range.mp hj
           rw [ih (i-d+j) (by omega)]
         _ = w i := by rw [← hw (i-d),he]

theorem finite_window_injection {V : Type*} (f : V → ℕ → M)
    (hf : Function.Injective f) (hr : ∀ v, recurrence d c (f v)) :
    Function.Injective (fun v (i : Fin d) => f v i) := by
  intro v w h
  exact hf (recurrence_agree (hr v) (hr w) (fun i hi => congrFun h ⟨i,hi⟩))

end QV.Simul
