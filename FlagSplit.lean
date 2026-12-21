import FlagGraph

/-! Factorization after putting the short strand first. Entries are in
scaled coordinates. The grade restriction is independent of the sizes
of the two strands. -/
noncomputable section
open Matrix Finset
namespace QV.Flags

variable {I J K : Type*} {R : Type*} [CommRing R]

def raises (i : I → ℕ) (j : J → ℕ) (X : Matrix I J R) : Prop :=
  ∀ a b, j b ≤ i a → X a b = 0

def jumps (i : I → ℕ) (j : J → ℕ) (X : Matrix I J R) : Prop :=
  ∀ a b, j b ≤ i a + 1 → X a b = 0

theorem jumps.raises {i : I → ℕ} {j : J → ℕ} {X : Matrix I J R} (h : jumps i j X) :
    raises i j X := fun a b hab => h a b (by omega)

theorem raises_mul [Fintype J] {i : I → ℕ} {j : J → ℕ} {k : K → ℕ}
    {X : Matrix I J R} {Y : Matrix J K R} (hX : raises i j X) (hY : raises j k Y) :
    jumps i k (X * Y) := by
  intro a b hab
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro c _
  rcases le_or_gt (j c) (i a) with hc|hc
  · rw [hX a c hc, zero_mul]
  · rw [hY c b (by omega), mul_zero]

theorem raises_add {i : I → ℕ} {j : J → ℕ} {X Y : Matrix I J R}
    (hX : raises i j X) (hY : raises i j Y) : raises i j (X + Y) :=
  fun a b hab => by simp [Matrix.add_apply, hX a b hab,hY a b hab]

theorem raises_sub {i : I → ℕ} {j : J → ℕ} {X Y : Matrix I J R}
    (hX : raises i j X) (hY : raises i j Y) : raises i j (X - Y) :=
  fun a b hab => by simp [Matrix.sub_apply, hX a b hab,hY a b hab]

variable [Fintype I] [DecidableEq I]

theorem unitriangular_preserves {i : I → ℕ} {j : J → ℕ} {A : Matrix I I R}
    {Z : Matrix I J R} (hA : raises i i A) (hZ : raises i j Z) :
    raises i j ((1 + A) * Z) := by
  rw [Matrix.add_mul,Matrix.one_mul]
  exact raises_add hZ (raises_mul hA hZ).raises

omit [DecidableEq I] in
theorem change_block {i : I → ℕ} {j : J → ℕ} {Y : Matrix J I R}
    {Z : Matrix I J R} (hY : raises j i Y) (hZ : raises i j Z) (B : Matrix J J R)
    (a b : J) (hab : j b = j a + 1) :
    (B - Y * Z) a b = B a b := by
  rw [Matrix.sub_apply, raises_mul hY hZ a b hab.le, sub_zero]

variable [Fintype J] [DecidableEq J]

theorem upper_lower (A : Matrix I I R) (B : Matrix J J R) (Y : Matrix J I R)
    (Z : Matrix I J R) :
    fromBlocks (B - Y * Z) Y 0 A * fromBlocks 1 0 Z 1 =
    fromBlocks B Y (A * Z) A := by
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one,
    zero_add,sub_add_cancel]

omit [Fintype J] [DecidableEq J] in
theorem split_bijection (A : Matrix I I R) (Y : Matrix J I R)
    (A' : Matrix I I R) (ha : A * A' = 1) (hb : A' * A = 1) :
    Function.Bijective (fun x : Matrix J J R × Matrix I J R =>
      (x.1 + Y * x.2,A * x.2)) := by
  let g : Matrix J J R × Matrix I J R → Matrix J J R × Matrix I J R :=
    fun x => (x.1 - Y * (A' * x.2),A' * x.2)
  have h : ∀ X : Matrix I J R, A' * (A * X) = X := by
    intro X
    rw [← Matrix.mul_assoc,hb,Matrix.one_mul]
  have h' : ∀ X : Matrix I J R, A * (A' * X) = X := by
    intro X
    rw [← Matrix.mul_assoc,ha,Matrix.one_mul]
  constructor
  · apply Function.LeftInverse.injective (g := g)
    rintro ⟨X,Z⟩
    simp only [g,h, add_sub_cancel_right]
  · apply Function.RightInverse.surjective (g := g)
    rintro ⟨X,Z⟩
    simp only [g,h', sub_add_cancel]

end QV.Flags
