import Mathlib.Tactic.Abel
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Group.Units.Basic

noncomputable section
namespace QV.Fusion

/- Two-sided divided differences in an arbitrary ring. When X = Y
these give first variations with no commutativity assumed of D. -/
variable {R : Type*} [Ring R]

def value (X : R) : List R → R
  | [] => 0
  | a :: l => a + X * value X l

def variation (X Y D : R) : List R → R
  | [] => 0
  | _ :: l => D * value Y l + X * variation X Y D l

theorem divided_difference (X Y : R) (l : List R) :
    variation X Y (X - Y) l = value X l - value Y l := by
  induction l with
  | nil => simp [variation, value]
  | cons a l ih =>
    simp only [value,variation,ih,sub_mul,mul_sub]
    abel

theorem value_commute {Y : R} {l : List R}
    (h : ∀ a ∈ l, Commute Y a) : Commute Y (value Y l) := by
  induction l with
  | nil => exact Commute.zero_right _
  | cons a l ih =>
    exact (h a (by simp)).add_right ((Commute.refl Y).mul_right (ih (by
      intro b hb
      exact h b (by simp [hb]))))

theorem variation_left (X Y D : R) (l : List R) :
    variation X Y (X * D) l = X * variation X Y D l := by
  induction l with
  | nil => simp [variation]
  | cons a l ih => rw [variation, variation, ih, mul_assoc X D, ← mul_add]

theorem variation_right (X Y D : R) {l : List R}
    (h : ∀ a ∈ l, Commute Y a) :
    variation X Y (D * Y) l = variation X Y D l * Y := by
  induction l with
  | nil => simp [variation]
  | cons a l ih =>
    have hl : ∀ b ∈ l, Commute Y b := fun b hb => h b (by simp [hb])
    rw [variation,variation,ih hl,add_mul,mul_assoc D,(value_commute hl).eq,
      ← mul_assoc D, mul_assoc X]

theorem variation_zero (X Y : R) (l : List R) :
    variation X Y 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [variation, ih]

theorem variation_last {X Y D : R} (a u : R) (l : List R)
    (hx : X * D = 0) (hy : D * Y = 0) :
    variation X Y D (a :: u :: l) = D * u := by
  rw [variation, value, ← variation_left, hx, variation_zero,
    mul_add, ← mul_assoc D Y, hy, zero_mul, add_zero, add_zero]

theorem triangular_kernel {X Y : R} {f : R → R}
    (hl : ∀ D, f (X * D) = X * f D) (hr : ∀ D, f (D * Y) = f D * Y)
    (hb : ∀ D, X * D = 0 → D * Y = 0 → f D = 0 → D = 0)
    {m n : ℕ} {D : R} (hx : X ^ m * D = 0) (hy : D * Y ^ n = 0)
    (hf : f D = 0) : D = 0 := by
  induction m generalizing D with
  | zero => simpa using hx
  | succ m ihm =>
    induction n generalizing D with
    | zero => simpa using hy
    | succ n ihn =>
      apply hb D _ _ hf
      · apply ihm
        · rw [← mul_assoc, ← pow_succ]; exact hx
        · rw [mul_assoc, hy, mul_zero]
        · rw [hl, hf, mul_zero]
      · apply ihn
        · intro d e1 e2 e3
          exact ihm e1 (by rw [pow_succ, ← mul_assoc, e2, zero_mul]) e3
        · rw [← mul_assoc, hx, zero_mul]
        · rw [mul_assoc, ← pow_succ']; exact hy
        · rw [hr,hf,zero_mul]

theorem injective_variation {X Y D a : R} {u : Rˣ} {l : List R}
    {m n : ℕ} (hx : X ^ m = 0) (hy : Y ^ n = 0)
    (hc : ∀ b ∈ (a :: (u : R) :: l), Commute Y b)
    (hv : variation X Y D (a :: (u : R) :: l) = 0) : D = 0 := by
  apply triangular_kernel (m := m) (n := n) (X := X) (Y := Y)
    (f := fun z => variation X Y z (a :: (u : R) :: l))
    (fun z => variation_left _ _ _ _) (fun z => variation_right _ _ _ hc)
    _ (by rw [hx,zero_mul]) (by rw [hy,mul_zero]) hv
  intro d h1 h2 h3
  rw [variation_last _ _ _ h1 h2] at h3
  calc
    d = d * (u : R) * ↑(u⁻¹) := by rw [mul_assoc,Units.mul_inv,mul_one]
    _ = 0 := by rw [h3,zero_mul]

theorem unique_nilpotent_solution {X Y a : R} {u : Rˣ} {l : List R}
    {m n : ℕ} (hx : X ^ m = 0) (hy : Y ^ n = 0)
    (hc : ∀ b ∈ (a :: (u : R) :: l), Commute Y b)
    (he : value X (a :: (u : R) :: l) = value Y (a :: (u : R) :: l)) :
    X = Y := by
  apply sub_eq_zero.mp
  exact injective_variation hx hy hc (by rw [divided_difference,he,sub_self])

end QV.Fusion
