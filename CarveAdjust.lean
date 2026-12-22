import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Carve

/-! Simultaneous solution of the two character equations
for the residual twist, in any abelian group. -/
variable {G : Type*} [CommGroup G]
def adjust (x y : G) (u v : ℤ) : G := x ^ u * y ^ v

theorem bezout_root (x y : G) (u v n q : ℤ)
    (rel : x ^ q = y ^ n) (comb : u*n + v*q = 1) :
    (adjust x y u v) ^ n = x := by
  rw [adjust, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm v, zpow_mul y,
    ← rel, ← zpow_mul, mul_comm q, ← zpow_add, comb, zpow_one]

theorem bezout_both (x y : G) (u v n q : ℤ)
    (rel : x ^ q = y ^ n) (comb : u*n + v*q = 1) :
    (adjust x y u v) ^ n = x ∧ (adjust x y u v) ^ q = y := by
  refine ⟨bezout_root _ _ _ _ _ _ rel comb, ?_⟩
  have h := bezout_root _ _ v u q n rel.symm ((add_comm _ _).trans comb)
  rwa [adjust, mul_comm, ← adjust]

theorem twist_relation (d c : G) (n q w : ℤ) (k : ℤ) (hk : 2*k = n*(n-1))
    (hc : c ^ q = c ^ (2:ℤ)) (hd : d ^ q = c ^ (w*n)) :
    (c ^ k / d) ^ q = (c ^ (n-1-w)) ^ n := by
  rw [div_zpow, hd, ← zpow_mul, mul_comm k, zpow_mul, hc, ← zpow_mul, hk,
      div_eq_mul_inv, ← zpow_sub, ← zpow_mul]
  congr 1
  ring

theorem normalize_det (b d m : G) (n : ℤ) (hb : b ^ n = m / d) :
    d * b ^ n = m := by rw [hb, mul_div_cancel]

end QV.Carve
