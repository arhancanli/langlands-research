import CutFiltration

/-! Apply the coefficient argument directly to each extra linear
factor X*A+z_i, with value of z_i strictly below the matched value. -/
noncomputable section
namespace QV.Cut.Steps
open Polynomial Finset

variable {R : Type*} [CommRing R] (V : QV.Cut.Steps R) {a b w g u : ℤ}
  {P P' : R[X]} {A z e : R} {d : ℕ}

def lin (z A : R) : R[X] := C z + C A * X

theorem linear_bound (hz : z ∈ V.F b) (hA : A ∈ V.F u) :
    V.bound (lin z A) b (u-b) := by
  intro l
  cases l with
  | zero => simpa [lin,coeff_C,coeff_C_mul,coeff_X] using hz
  | succ l =>
    cases l with
    | zero => simpa [lin,coeff_C,coeff_C_mul,coeff_X,show b+(u-b)=u by omega] using hA
    | succ l =>
      simp [lin]

theorem extra_linear (hp : V.bound P' a (u-w)) (hd : V.leading (P'-P) (a+g) (u-w) d)
    (hg : 0 ≤ g) (hA : A ∈ V.F u) (hz : z ∈ V.F b) (hpt : V.point z b)
    (he : e ∈ V.F (w+g)) (hb : b<w) :
    V.bound (P' * lin (z+e) A) (a+b) (u-w) ∧
    V.leading (P' * lin (z+e) A - P * lin z A) (a+b+g) (u-w) d := by
  refine V.preserve hp hd (V.linear_bound hz hA) (V.linear_bound ?_ hA) ?_ (by omega) ?_
  · exact (V.F b).add_mem hz (V.dec (by omega) he)
  · rw [show lin (z+e) A-lin z A=C e by unfold lin; rw [map_add]; ring]
    intro l
    cases l with
    | zero => simpa using (show e ∈ V.F (b+g+1) from V.dec (by omega) he)
    | succ l => simp
  · simpa [lin,coeff_C_mul,coeff_X] using hpt

theorem all_factors {ι : Type*} (s : Finset ι) (Z E : ι → R) (B : ι → ℤ)
    (hp : V.bound P' a (u-w)) (hd : V.leading (P'-P) (a+g) (u-w) d)
    (hg : 0 ≤ g) (hA : A ∈ V.F u)
    (hx : ∀ i ∈ s, Z i ∈ V.F (B i) ∧ V.point (Z i) (B i) ∧
      E i ∈ V.F (w+g) ∧ B i < w) :
    V.bound (P' * ∏ i ∈ s, lin (Z i+E i) A) (a+∑ i ∈ s, B i) (u-w) ∧
    V.leading (P' * (∏ i ∈ s, lin (Z i+E i) A) - P * ∏ i ∈ s, lin (Z i) A)
      (a+(∑ i ∈ s, B i)+g) (u-w) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using And.intro hp hd
  | @insert i s hi ih =>
    obtain ⟨hz,hpt,he,hb⟩ := hx i (mem_insert_self _ _)
    obtain ⟨h1,h2⟩ := ih (fun j hj => hx j (mem_insert_of_mem hj))
    have hh := V.extra_linear h1 h2 hg hA hz hpt he hb
    rw [prod_insert hi,prod_insert hi,sum_insert hi,
        mul_comm (lin (Z i+E i) A),mul_comm (lin (Z i) A),← mul_assoc,← mul_assoc,
        add_comm (B i),← add_assoc]
    exact hh

end QV.Cut.Steps
