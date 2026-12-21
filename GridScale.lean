import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.GCongr

/-! Integer exponents suffice in the dyadic grid lemma.
Use t=2^n and q=2^floor(n/A) so that q^A ≤ t ≤ 2^A q^A. -/
noncomputable section
open Finset Filter
namespace QV.Grid

def gridSize (A n : ℕ) := 2 ^ (n / A)
def height (n : ℕ) : ℝ := 2 ^ n

theorem size_pos (A n : ℕ) : 0 < (gridSize A n : ℝ) := by
  simp only [gridSize, Nat.cast_pow, Nat.cast_ofNat]
  positivity

theorem height_pos (n : ℕ) : 0 < height n := by unfold height; positivity

theorem size_lower (A n : ℕ) : (gridSize A n : ℝ) ^ A ≤ height n := by
  simp only [gridSize, height, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self _ _)

theorem size_upper {A : ℕ} (hA : 0 < A) (n : ℕ) :
    height n ≤ 2 ^ A * (gridSize A n : ℝ) ^ A := by
  simp only [gridSize, height, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add]
  refine pow_le_pow_right₀ (by norm_num) ?_
  have hm := Nat.mod_lt n hA
  have hd := Nat.div_add_mod n A
  rw [Nat.mul_comm A] at hd
  omega

theorem size_summable {A : ℕ} (hA : 0 < A) :
    Summable fun n => (gridSize A n : ℝ)⁻¹ := by
  let f := fun p : ℕ × Fin A => (2⁻¹ : ℝ) ^ p.1
  let pack := fun n : ℕ => (n / A, (⟨n % A, Nat.mod_lt n hA⟩ : Fin A))
  have hi : Function.Injective pack := by
    intro n m h
    have hd : n / A = m / A := congrArg Prod.fst h
    have hm : n % A = m % A := congrArg (fun v => v.2.val) h
    have he := Nat.div_add_mod n A
    rw [hd, hm, Nat.div_add_mod] at he
    exact he.symm
  have hg : Summable (fun n : ℕ => (2⁻¹ : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hf : Summable f := by
    refine (summable_prod_of_nonneg (show 0 ≤ f from fun p => by
      change 0 ≤ (2⁻¹ : ℝ) ^ p.1
      positivity)).2 ⟨fun _ => Summable.of_finite, ?_⟩
    simpa [f, tsum_fintype] using hg.mul_left (A:ℝ)
  simpa [Function.comp_def, pack, f, gridSize, inv_pow] using hf.comp_injective hi

theorem scale_bound {q t : ℝ} (hq : 0 < q) (ht : 0 < t) (D B j : ℕ)
    (lo : q^(B+j+1) ≤ t) (hi : t ≤ 2^(B+j+1) * q^(B+j+1)) :
    q^j * (q^B / t + t^D / q^((B+j+1)*D+j+1)) ≤
      (1 + (2:ℝ)^((B+j+1)*D)) * q⁻¹ := by
  have h1 : q^j * (q^B / t) ≤ 1 * q⁻¹ := by
    rw [one_mul, ← mul_div_assoc, ← one_div, div_le_div_iff₀ ht hq, one_mul,
      mul_comm (q^j), ← pow_add, ← pow_succ]
    exact lo
  have h2 : q^j * (t^D / q^((B+j+1)*D+j+1)) ≤ 2^((B+j+1)*D) * q⁻¹ := by
    have h := pow_le_pow_left₀ ht.le hi D
    rw [mul_pow, ← pow_mul, ← pow_mul] at h
    rw [← mul_div_assoc, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hq,
      pow_succ q, pow_add q]
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
      (pow_nonneg hq.le j)) hq.le) (by exact le_of_eq (by ring))
  rw [mul_add, add_mul (1:ℝ)]
  exact add_le_add h1 h2

theorem dyadic_bound (n D B j : ℕ) :
    let q : ℝ := gridSize (B+j+1) n
    let t := height n
    q^j * (q^B / t + t^D / q^((B+j+1)*D+j+1)) ≤
      (1 + (2:ℝ)^((B+j+1)*D)) * q⁻¹ :=
  scale_bound (size_pos _ _) (height_pos _) D B j (size_lower _ _) (size_upper (by omega) _)

end QV.Grid
