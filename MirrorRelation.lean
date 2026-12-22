import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Subgroup.Ker

noncomputable section
namespace QV.Mirror

/-! Exact noncommutative product in the attaching surface.
Only the abelianization is used before solving the final relation. -/

variable {G A : Type*} [Group G] [CommGroup A]

theorem power_after_product (q : G →* A) (d : ℕ) (xs : List G) :
    q (xs.map (fun x => x^d)).prod = q xs.prod ^ d := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.prod_cons, map_mul, ih, map_pow, mul_pow]

theorem product_period (q : G →* A) (n : ℕ) (xs : List G)
    (finite : ∀ x ∈ xs, x^n = 1) : q xs.prod ^ n = 1 := by
  rw [← power_after_product]
  have r : (xs.map (fun x => x^n)).prod = 1 := by
    clear q
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, finite x (List.mem_cons_self ..),
        ih (fun t h => finite t (List.mem_cons_of_mem _ h)), one_mul]
  rw [r,map_one]

theorem final_boundary (q : G →* A) (n : ℕ) (tame wild : List G)
    (balance : q tame.prod * q wild.prod = 1)
    (finite : ∀ x ∈ wild, x^n = 1) :
    (tame.map (fun x => x^n)).prod ∈ q.ker := by
  rw [MonoidHom.mem_ker, power_after_product]
  have h := congrArg (fun x : A => x ^ n) balance
  simpa only [mul_pow, product_period q n wild finite, one_pow, mul_one] using h

theorem reverse_edges (ys : List G) :
    (ys.reverse.map (fun y => y⁻¹)).prod = ys.prod⁻¹ := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ih, List.map_singleton,
      List.prod_singleton, List.prod_cons, mul_inv_rev]

theorem relation_correction (edges comms : List G)
    (fixed : comms.prod = edges.prod) :
    comms.prod * (edges.reverse.map (fun y => y⁻¹)).prod = 1 := by
  rw [reverse_edges, fixed, mul_inv_cancel]

end QV.Mirror
