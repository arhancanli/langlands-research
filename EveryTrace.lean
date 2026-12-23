import EveryOrder
import EveryPositive

noncomputable section
namespace QV.Every

open Filter
open scoped Topology

variable {S : Type*} [CommRing S]

/-- The inverse twists have the same order on the norm. -/
theorem weighted_order (o : S →+ ℚ) (x y W : S)
    (h : o (x*W) = o (y*W)) :
    o (2*(2-x-y)*W) = 4*(o W - o (x*W)) := by
  rw [mul_assoc, sub_mul, sub_mul, two_mul, two_mul, map_add, map_sub, map_sub, map_add]
  linarith

theorem two_residues [DecidableEq S] (o : S →+ ℚ) (x y W : S)
    (hu : o (2*W) = 0) (ht : o (2*x*W) = o (2*y*W))
    (hd : o (2*x*W) = 2*(1 + if x*x=1 then 1 else 0)) :
    o (2*(2-x-y)*W) = if x*x=1 then -8 else -4 := by
  rw [two_mul, map_add] at hu
  rw [mul_assoc, mul_assoc 2 y, two_mul, two_mul (y*W), map_add, map_add] at ht
  rw [mul_assoc, two_mul, map_add] at hd
  rw [weighted_order o x y W (by linarith)]
  split <;> split_ifs at hd <;> linarith

theorem trace_obstruction {ι : Type*}
    (D : S →+ ℚ) (A B C a b x y : S)
    (ha : a*b=1) (hx : x*y=1)
    (hA : D (A*(b*A)) = 1)
    (hAx : D (x*(A*(b*A))) ≤ 0)
    (hAy : D (y*(A*(b*A))) = -1)
    (hR : D ((A+B)*(b*A+C)) = 1)
    (hY : D ((A+x*B)*(b*A+y*C)) = 1)
    (hz : D (x*b*(A+B)^2+y*b*(A+x*B)^2+y*a*(b*A+C)^2+x*a*(b*A+y*C)^2) = 0)
    (χ z : ι → ℂ) (w : ℝ → ι → ℝ) (hw : ∀ s, 1 < s → ∀ i, 0 ≤ w s i)
    (f : ℝ → ℝ)
    (hsum : ∀ s, 1 < s → HasSum (fun i => w s i * mass (χ i) (z i)) (f s))
    (ht : Tendsto (fun s => (s-1) * f s) (𝓝[>] 1)
      (𝓝 (4 * (D (((A+B)-a*(b*A+y*C))*((b*A+C)-b*(A+x*B))) : ℝ)))) :
    False := by
  have h := square_residue χ z w hw f _ hsum ht
  refine impossible_order D A B C a b x y ha hx hA hAx hAy hR hY hz ?_
  apply Rat.cast_nonneg (K := ℝ) |>.mp
  linarith

end QV.Every
