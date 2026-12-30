import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Junction

open IsLocalRing Finset

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

theorem closed_contact [IsLocalRing A] [IsLocalRing B] (f : A →+* B) [IsLocalHom f]
    (x : A) : residue B (f x) ≠ 0 ↔ residue A x ≠ 0 := by
  rw [residue_ne_zero_iff_isUnit, residue_ne_zero_iff_isUnit, isUnit_map_iff]

theorem branch_contact [IsLocalRing A] [IsLocalRing B] [IsLocalRing C]
    (f : A →+* B) (g : A →+* C) [IsLocalHom f] [IsLocalHom g]
    (x : A) : residue B (f x) ≠ 0 ↔ residue C (g x) ≠ 0 :=
  (closed_contact f x).trans (closed_contact g x).symm

theorem gap_unit [IsLocalRing A] {x y : A} (h : residue A x ≠ residue A y) :
    IsUnit (x - y) := by
  rw [← residue_ne_zero_iff_isUnit, map_sub]
  exact sub_ne_zero.mpr h

/-- On a diagonal operator with separated eigenvalues the only
    eigenvectors of eigenvalue z(i) have zero coordinates off i. -/
theorem eigenline {ι : Type*} [IsLocalRing A] (z v : ι → A) (i : ι)
    (h : Function.Injective (fun j => residue A (z j)))
    (hv : ∀ j, z j * v j = z i * v j)
    {j : ι} (hne : j ≠ i) : v j = 0 := by
  have hu := gap_unit (x := z j) (y := z i) (h.ne hne)
  have hm : (z j - z i) * v j = 0 := by rw [sub_mul, hv j, sub_self]
  obtain ⟨u, hu⟩ := hu
  rw [← hu] at hm
  exact (Units.mul_right_eq_zero u).mp hm

/-- For a subspace in the proposed order, its outside coordinates
    of successive generators vanish by a triangular recursion. -/
theorem flag_order [IsLocalRing A] (z : ℕ → A) (v : ℕ → ℕ → A)
    (d j : ℕ) (h : ∀ i < d, residue A (z j) ≠ residue A (z i))
    (hv : ∀ i, i < d → (∀ t, t < i → v t j = 0) → z j * v i j = z i * v i j)
    (i : ℕ) (hi : i < d) : v i j = 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hu := gap_unit (x := z j) (y := z i) (h i hi)
    have hm : (z j - z i) * v i j = 0 := by
      rw [sub_mul, hv i hi (fun t ht => ih t ht (by omega)), sub_self]
    obtain ⟨u, hu⟩ := hu
    rw [← hu] at hm
    exact (Units.mul_right_eq_zero u).mp hm

variable {k : Type*} [Field k]

theorem recover_ordered (z : ℕ → k) (d : ℕ) (hz : ∀ i < d, z i ≠ 0) :
    (∏ i ∈ range (d+1), z i) / (∏ i ∈ range d, z i) = z d := by
  have hh : (∏ i ∈ range d, z i) ≠ 0 := prod_ne_zero_iff.mpr (fun i hi => hz i (mem_range.mp hi))
  rw [prod_range_succ, mul_div_cancel_left₀ _ hh]

theorem block_step (d l : ℤ) :
    d*(l-d) - (d-1)*(l-(d-1)) = l+1-2*d := by ring

theorem block_separation {i j l : ℤ} (h : i < j) :
    l+1-2*j < l+1-2*i := by omega

end QV.Junction
