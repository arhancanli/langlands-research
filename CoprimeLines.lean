import CoprimeProduct
import CoprimeSpan
import Mathlib.Data.Fintype.BigOperators

namespace QV.Coprime
open Matrix
open scoped Kronecker

variable {k I J : Type*} [Field k]

theorem entry_nonzero {A : Matrix I I k} (h : A ≠ 0) : ∃ i j, A i j ≠ 0 := by
  by_contra! e
  exact h (Matrix.ext e)

theorem tensor_nonzero {A : Matrix I I k} {B : Matrix J J k} (h : A ≠ 0) (g : B ≠ 0) :
    A ⊗ₖ B ≠ 0 := by
  obtain ⟨i,j,ha⟩ := entry_nonzero h
  obtain ⟨u,v,hb⟩ := entry_nonzero g
  intro e
  exact mul_ne_zero ha hb (congrArg (fun M => M (i,u) (j,v)) e)

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem tensor_total (P : I → Matrix I I k) (Q : J → Matrix J J k)
    (hp : ∑ i, P i = 1) (hq : ∑ j, Q j = 1) :
    ∑ t : I × J, P t.1 ⊗ₖ Q t.2 = 1 := by
  calc
    _ = (∑ i, P i) ⊗ₖ (∑ j, Q j) := by
      ext ⟨i,u⟩ ⟨j,v⟩
      simp only [Matrix.sum_apply,Fintype.sum_prod_type,kronecker_apply,
        Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by rw [hp,hq,one_kronecker_one]

/-- A splitting into as many nonzero orthogonal idempotents as the
dimension, with distinct eigenvalues of order dividing d. -/
structure SplitLines (A : Matrix I I k) (P : I → Matrix I I k) (a : I → kˣ) (d : ℕ) : Prop where
  total : ∑ i, P i = 1
  nonzero : ∀ i, P i ≠ 0
  idem : ∀ i, P i * P i = P i
  orth : ∀ i j, i ≠ j → P i * P j = 0
  eigen : ∀ i, A * P i = (a i : k) • P i
  orders : ∀ i, a i ^ d = 1
  simple : Function.Injective a

theorem tensor_lines {A : Matrix I I k} {P : I → Matrix I I k} {a : I → kˣ}
    {B : Matrix J J k} {Q : J → Matrix J J k} {b : J → kˣ} {d e : ℕ}
    (cop : Nat.Coprime d e) (h : SplitLines A P a d) (g : SplitLines B Q b e) :
    SplitLines (A ⊗ₖ B) (fun t : I × J => P t.1 ⊗ₖ Q t.2)
      (fun t => a t.1 * b t.2) (d*e) where
  total := tensor_total P Q h.total g.total
  nonzero t := tensor_nonzero (h.nonzero t.1) (g.nonzero t.2)
  idem t := by rw [← mul_kronecker_mul,h.idem,g.idem]
  orth i j ne := by
    rw [← mul_kronecker_mul]
    by_cases he : i.1 = j.1
    · rw [g.orth _ _ (fun eq => ne (Prod.ext he eq)),kronecker_zero]
    · rw [h.orth _ _ he,zero_kronecker]
  eigen i := by
    rw [← mul_kronecker_mul,h.eigen,g.eigen,smul_kronecker,kronecker_smul,
      smul_smul,Units.val_mul]
  orders i := by
    rw [mul_pow,pow_mul,h.orders,one_pow,one_mul,Nat.mul_comm,pow_mul,g.orders,one_pow]
  simple := tensor_spectrum cop a b h.orders g.orders h.simple g.simple

def tested (S : Set (Matrix I I k)) (d : ℕ) : Set (Matrix I I k) :=
  {X | ∃ A ∈ S, ∃ P a, SplitLines A P a d ∧ ∃ i, X = P i}

omit [Fintype J] [DecidableEq J] in
theorem resolved_mem {A : Matrix I I k} {P : I → Matrix I I k} {a : I → kˣ}
    {d : ℕ} {S : Set (Matrix I I k)} (ha : A ∈ S) (p : SplitLines A P a d) :
    A ∈ Submodule.span k (tested S d) := by
  have eq : A = ∑ i, (a i : k) • P i := by
    simp_rw [← p.eigen,← Finset.mul_sum,p.total,mul_one]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (show P i ∈ tested S d from ⟨A,ha,P,a,p,i,rfl⟩))

theorem tensor_tests {d e : ℕ} (cop : Nat.Coprime d e)
    (S : Set (Matrix I I k)) (T : Set (Matrix J J k))
    (L : Set (Matrix (I × J) (I × J) k))
    (hs : Submodule.span k (tested S d) = ⊤) (ht : Submodule.span k (tested T e) = ⊤)
    (pairs : ∀ A ∈ S, ∀ B ∈ T, A ⊗ₖ B ∈ L) :
    Submodule.span k (tested L (d*e)) = ⊤ := by
  apply projector_span _ _ hs ht
  rintro _ ⟨A,ha,P,a,h,i,rfl⟩ _ ⟨B,hb,Q,b,g,j,rfl⟩
  exact ⟨_, pairs A ha B hb, _, _, tensor_lines cop h g, (i,j), rfl⟩

end QV.Coprime
