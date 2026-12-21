import Tree

/-! A trace test on a regular tree in the normalization without square roots.
The polynomial U n evaluated at a times t is a^n S_n(t), where a^2=q. -/
noncomputable section
open Polynomial QV.Tree.Geometry
namespace QV.Supply
variable {K : Type*} [Field K] (q : ℕ)

def U (K : Type*) [Field K] (q : ℕ) : ℕ → K[X]
  | 0 => 1
  | 1 => X
  | n+2 => X * U K q (n+1) - C (q:K) * U K q n

theorem sphere_diff (n : ℕ) : U K q (n+2) = P K q (n+2) + U K q n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [U,P,correction]
    ring
  | one =>
    simp [U,P,correction]
    ring
  | more n h₀ h₁ =>
    rw [U,P,show correction K q (n+2) = q by simp [correction]]
    conv_lhs => rw [h₁,h₀]
    conv_rhs => rhs; rw [U]
    ring

variable {V : Type*} {Q : ℕ} (G : Tree.Geometry V Q) (x : V)

open scoped Classical in
def root (p : K[X]) : K :=
  (aeval (G.T K 1) p) (fun z => if z = x then 1 else 0) x

theorem positive_sphere (n : ℕ) :
    root G x (P K Q (n+1)) = 0 := by
  classical
  rw [root, G.realizes, G.T_apply]
  apply Finset.sum_eq_zero
  intro y hy
  refine ite_eq_right ?_
  rintro rfl
  have h := (G.mem _ _ _).mp hy
  rw [(G.zero _ _).mpr rfl] at h
  exact Nat.zero_ne_add_one n h

theorem retreat (n : ℕ) :
    root G x (U K Q (n+2)) = root G x (U K Q n) := by
  rw [sphere_diff]
  have h := positive_sphere (K:=K) G x (n+1)
  unfold root at *
  rw [map_add,LinearMap.add_apply,Pi.add_apply,h,zero_add]

theorem even_moment (n : ℕ) :
    root G x (U K Q (2*n)) = 1 := by
  induction n with
  | zero => simp [root,U]
  | succ n h => rw [Nat.mul_succ,retreat,h]

theorem odd_moment (n : ℕ) :
    root G x (U K Q (2*n+1)) = 0 := by
  induction n with
  | zero => exact positive_sphere G x 0
  | succ n h => rw [show 2*(n+1)+1=2*n+1+2 by omega,retreat,h]

def twin (K : Type*) [Field K] (q n : ℕ) := U K q (n+2) - C (q:K) * U K q n

theorem twin_root (n : ℕ) : root G x (twin K Q (2*n)) = 1 - (Q:K) := by
  have h₀ := even_moment (K:=K) G x n
  have h₁ := (retreat (K:=K) G x (2*n)).trans h₀
  unfold twin root at *
  rw [map_sub,map_mul,aeval_C,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul,LinearMap.sub_apply,Pi.sub_apply,
    LinearMap.smul_apply,Pi.smul_apply,h₁,h₀,smul_eq_mul,mul_one]

end QV.Supply
