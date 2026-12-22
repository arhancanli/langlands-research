import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.LinearCombination

namespace QV.Excess

/- Row equations in increasing root tuple order. A missing coordinate
vector witnesses failure of surjectivity over every field of this characteristic. -/

theorem G2_height_3 (K : Type*) [Field K] [CharP K 2]
    (x1 : K) :
    ¬ (2 * x1 = 1) := by
  intro h1
  have hp : (2 : K) = 0 := CharP.cast_eq_zero K 2
  apply (zero_ne_one : (0 : K) ≠ 1)
  linear_combination h1 - (x1) * hp

theorem F4_height_3 (K : Type*) [Field K] [CharP K 2]
    (x1 x2 x3 : K) :
    ¬ (2 * x1 - x2 = 1 ∧
       x2 = 0 ∧
       2 * x2 - x3 = 0) := by
  rintro ⟨h1, h2, _⟩
  have hp : (2 : K) = 0 := CharP.cast_eq_zero K 2
  apply (zero_ne_one : (0 : K) ≠ 1)
  linear_combination h1 + h2 - (x1) * hp

theorem F4_height_4 (K : Type*) [Field K] [CharP K 3]
    (x1 x2 x3 : K) :
    ¬ (x1 - x2 = 1 ∧
       2 * x1 - x3 = 0 ∧
       x2 + x3 = 0) := by
  rintro ⟨h1, h2, h3⟩
  have hp : (3 : K) = 0 := CharP.cast_eq_zero K 3
  apply (zero_ne_one : (0 : K) ≠ 1)
  linear_combination h1 + h2 + h3 - (x1) * hp

theorem E6_height_3 (K : Type*) [Field K] [CharP K 2]
    (x1 x2 x3 x4 x5 : K) :
    ¬ (x1 - x3 = 0 ∧
       x3 + x4 = 1 ∧
       x2 - x4 = 0 ∧
       x3 + x5 = 0 ∧
       x4 + x5 = 0) := by
  rintro ⟨_, h2, _, h4, h5⟩
  have hp : (2 : K) = 0 := CharP.cast_eq_zero K 2
  apply (zero_ne_one : (0 : K) ≠ 1)
  linear_combination h2 + h4 + h5 - (x3 + x4 + x5) * hp

theorem E6_height_4 (K : Type*) [Field K] [CharP K 3]
    (x1 x2 x3 x4 x5 : K) :
    ¬ (x1 - x2 = 1 ∧
       x2 - x3 = 0 ∧
       x1 - x4 = 0 ∧
       x2 + x4 + x5 = 0 ∧
       x3 - x5 = 0) := by
  rintro ⟨h1, h2, h3, h4, h5⟩
  have hp : (3 : K) = 0 := CharP.cast_eq_zero K 3
  apply (zero_ne_one : (0 : K) ≠ 1)
  linear_combination h1 - h2 - h3 - h4 - h5 - (- x2) * hp

theorem E7_height_3 (K : Type*) [Field K] [CharP K 2]
    (x1 x2 x3 x4 x5 x6 : K) :
    ¬ (x1 - x2 = 0 ∧
       x2 - x4 = 0 ∧
       x4 + x5 = 1 ∧
       x3 - x5 = 0 ∧
       x4 + x6 = 0 ∧
       x5 + x6 = 0) := by
  rintro ⟨_, _, h3, _, h5, h6⟩
  have hp : (2 : K) = 0 := CharP.cast_eq_zero K 2
  apply (zero_ne_one : (0 : K) ≠ 1)
  linear_combination h3 + h5 + h6 - (x4 + x5 + x6) * hp

theorem E7_height_4 (K : Type*) [Field K] [CharP K 3]
    (x1 x2 x3 x4 x5 x6 : K) :
    ¬ (x1 - x2 = 0 ∧
       x2 - x3 = 1 ∧
       x3 - x4 = 0 ∧
       x2 - x5 = 0 ∧
       x3 + x5 + x6 = 0 ∧
       x4 - x6 = 0) := by
  rintro ⟨_, h2, h3, h4, h5, h6⟩
  have hp : (3 : K) = 0 := CharP.cast_eq_zero K 3
  apply (zero_ne_one : (0 : K) ≠ 1)
  linear_combination h2 - h3 - h4 - h5 - h6 - (- x3) * hp

theorem E7_height_5 (K : Type*) [Field K] [CharP K 2]
    (x1 x2 x3 x4 x5 x6 : K) :
    ¬ (x1 - x2 = 1 ∧
       x2 - x3 = 0 ∧
       x1 - x4 = 0 ∧
       x2 + x4 - x5 = 0 ∧
       x3 + x5 - x6 = 0 ∧
       x5 = 0) := by
  rintro ⟨h1, _, h3, h4, _, h6⟩
  have hp : (2 : K) = 0 := CharP.cast_eq_zero K 2
  apply (zero_ne_one : (0 : K) ≠ 1)
  linear_combination h1 + h3 + h4 + h6 - (x1) * hp

theorem E7_height_9 (K : Type*) [Field K] [CharP K 2]
    (x1 x2 x3 x4 : K) :
    ¬ (x1 = 1 ∧
       x1 + x2 - x3 = 0 ∧
       x2 - x4 = 0 ∧
       x3 + x4 = 0) := by
  rintro ⟨h1, h2, h3, h4⟩
  have hp : (2 : K) = 0 := CharP.cast_eq_zero K 2
  apply (zero_ne_one : (0 : K) ≠ 1)
  linear_combination h1 + h2 + h3 + h4 - (x1 + x2) * hp

end QV.Excess
