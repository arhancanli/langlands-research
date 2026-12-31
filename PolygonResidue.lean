import Mathlib.Algebra.MvPolynomial.Funext

noncomputable section
namespace QV.Polygon

open MvPolynomial

variable {ι R k : Type} [CommRing R] [Field k] [Infinite k]

theorem torus_ext {f g : MvPolynomial ι k}
    (h : ∀ x : ι → k, (∀ i, x i ≠ 0) → eval x f = eval x g) : f = g := by
  apply MvPolynomial.funext_set (fun _ => Set.univ \ ({0} : Set k))
    (fun _ => Set.infinite_univ.sdiff (Set.finite_singleton _))
  intro x hx
  exact h x fun i hi => (hx i (Set.mem_univ i)).2 hi

/-- Nonempty Zariski open parts suffice for the leading residue test.
The excluded polynomial may encode all poles of finitely many intertwiners. -/
theorem avoid_open {f g d : MvPolynomial ι k} (hd : d ≠ 0)
    (h : ∀ x : ι → k, (∀ i, x i ≠ 0) → eval x d ≠ 0 → eval x f = eval x g) :
    f = g := by
  apply mul_left_cancel₀ hd
  apply torus_ext
  intro x ht
  rw [map_mul, map_mul]
  by_cases hx : eval x d = 0
  · simp [hx]
  rw [h x ht hx]

theorem residue_vanishes (q : R →+* k) (surj : Function.Surjective q)
    (f : MvPolynomial ι R) (d : MvPolynomial ι k) (hd : d ≠ 0)
    (h : ∀ y : ι → R, (∀ i, q (y i) ≠ 0) →
      eval (q ∘ y) d ≠ 0 → q (eval y f) = 0) :
    MvPolynomial.map q f = 0 := by
  apply avoid_open hd
  intro x hx hdx
  choose y hy using fun i => surj (x i)
  have he : q ∘ y = x := funext hy
  rw [← he, ← map_eval, map_zero]
  apply h y (fun i => (hy i).symm ▸ hx i)
  rw [he]
  exact hdx

theorem detect_coefficient (q : R →+* k) (surj : Function.Surjective q)
    (f : MvPolynomial ι R) (d : MvPolynomial ι k) (hd : d ≠ 0)
    (m : ι →₀ ℕ) (hm : q (f.coeff m) ≠ 0) :
    ∃ y : ι → R, (∀ i, q (y i) ≠ 0) ∧ eval (q ∘ y) d ≠ 0 ∧ q (eval y f) ≠ 0 := by
  by_contra h
  have he := residue_vanishes q surj f d hd (fun y hy hdy =>
    by_contradiction fun hb => h ⟨y,hy,hdy,hb⟩)
  apply hm
  rw [← coeff_map, he]
  simp

end QV.Polygon
