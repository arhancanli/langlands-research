import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

noncomputable section
namespace QV.OrbitClass

open Finset
variable {I A : Type*} [Fintype A]

/-- The sign of a virtual constituent is fixed by its rank. -/
theorem one_signed_entry (f : A → ℤ) (d : A → ℤ)
    (hn : ∑ a, f a * f a = 1) (hd : ∀ a, 0 < d a) (hr : 0 < ∑ a, f a * d a) :
    ∃ x, f x = 1 ∧ ∀ y, y ≠ x → f y = 0 := by
  classical
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ a, f a * f a ≠ 0 by omega)
  have he : (∑ y ∈ univ.erase x, f y * f y) + f x * f x = 1 :=
    (sum_erase_add _ (fun a => f a * f a) (mem_univ x)).trans hn
  have h0 : 0 ≤ ∑ y ∈ univ.erase x, f y * f y := sum_nonneg fun _ _ => mul_self_nonneg _
  have he0 : (∑ y ∈ univ.erase x, f y * f y) = 0 := by
    have hxx : 0 ≤ f x * f x := mul_self_nonneg _
    omega
  have hy : ∀ y, y ≠ x → f y = 0 := by
    intro y e
    have h := (sum_eq_zero_iff_of_nonneg (fun y _ => mul_self_nonneg (f y))).mp he0
    simpa using h y (mem_erase.mpr ⟨e,mem_univ y⟩)
  rw [sum_eq_single x (fun y _ e => by rw [hy y e, zero_mul]) (by simp)] at hr
  have pos := pos_of_mul_pos_left hr (hd x).le
  have hxx : f x * f x = 1 := by omega
  exact ⟨x, by nlinarith, hy⟩

theorem orthogonal_distinct {f g : A → ℤ} {x y : A}
    (fx : f x = 1) (fy : ∀ a, a ≠ x → f a = 0) (gy : g y = 1)
    (h : ∑ a, f a * g a = 0) : x ≠ y := by
  rintro rfl
  rw [sum_eq_single x (fun a _ e => by rw [fy a e, zero_mul]) (by simp),fx,gy] at h
  simp at h

/-- If every top-induced cusp has positive multiplicity, there are no unaccounted rows. -/
theorem complete_correspondence [Fintype I] (f : I → A → ℤ) (d : A → ℤ)
    (m : I → ℤ) (hd : ∀ a, 0 < d a) (hr : ∀ i, 0 < ∑ a, f i a * d a)
    (hn : ∀ i, ∑ a, f i a * f i a = 1)
    (ho : ∀ i j, i ≠ j → ∑ a, f i a * f j a = 0)
    (hp : ∀ a, 0 < ∑ i, m i * f i a) :
    ∃ e : I ≃ A, (∀ i, f i (e i) = 1) ∧
      (∀ i a, a ≠ e i → f i a = 0) ∧
      ∀ i, (∑ j, m j * f j (e i)) = m i := by
  classical
  choose b hb hz using fun i => one_signed_entry (f i) d (hn i) hd (hr i)
  have inj : Function.Injective b := by
    intro i j e
    by_contra h
    exact orthogonal_distinct (hb i) (hz i) (hb j) (ho i j h) e
  have sur : Function.Surjective b := by
    intro a
    obtain ⟨i,_,h⟩ := exists_ne_zero_of_sum_ne_zero (hp a).ne'
    exact ⟨i, by
      by_contra e
      exact h (by rw [hz i a (Ne.symm e),mul_zero])⟩
  refine ⟨Equiv.ofBijective b ⟨inj,sur⟩,hb,hz,?_⟩
  intro i
  change ∑ j, m j * f j (b i) = m i
  rw [sum_eq_single i (fun j _ hj => by rw [hz j (b i) (fun e => hj (inj e.symm)),mul_zero])
    (by simp),hb,mul_one]

omit [Fintype A] in
theorem same_multiplicities {e : I ≃ A} [Fintype I] (f : I → A → ℤ)
    (hu : ∀ i, f i (e i) = 1) (hz : ∀ i a, a ≠ e i → f i a = 0)
    (m : I → ℤ) (a : A) : ∑ i, m i * f i a = m (e.symm a) := by
  classical
  rw [sum_eq_single (e.symm a)]
  · have h : f (e.symm a) a = 1 := by simpa using hu (e.symm a)
    rw [h,mul_one]
  · intro i _ x
    have he : a ≠ e i := fun h => x (by rw [h,e.symm_apply_apply])
    rw [hz _ _ he,mul_zero]
  · simp

end QV.OrbitClass
