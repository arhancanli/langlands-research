import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Complex.Basic

/-! Persistence of the powers of a self-adjoint operator under a
bounded test. The test need not commute with the operator. -/
noncomputable section
open scoped InnerProductSpace
namespace QV.Simul
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  (T : E →L[ℂ] E) (R : E →L[ℂ] F)

def silent : Submodule ℂ E where
  carrier := {x | ∀ n : ℕ, R ((T^n) x) = 0}
  add_mem' := by
    intro x y hx hy n
    rw [map_add,map_add,hx n,hy n,zero_add]
  zero_mem' := by intro n; simp
  smul_mem' := by
    intro a x hx n
    rw [map_smul,map_smul,hx n,smul_zero]

theorem silent_closed : IsClosed (silent T R : Set E) := by
  change IsClosed {x | ∀ n : ℕ, R ((T^n) x) = 0}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_eq
    (R.continuous.comp (T^n).continuous) continuous_const

theorem silent_stable {x : E} (hx : x ∈ silent T R) : T x ∈ silent T R := by
  intro n
  have := hx (n+1)
  rw [pow_succ] at this
  exact this

variable {T}
theorem orthogonal_stable
    (hT : ∀ x y : E, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ)
    {K : Submodule ℂ E} (hs : ∀ z ∈ K, T z ∈ K) {x : E}
    (hx : x ∈ Kᗮ) : T x ∈ Kᗮ := by
  rw [Submodule.mem_orthogonal]
  intro y hy
  rw [← hT]
  exact (K.mem_orthogonal x).mp hx (T y) (hs y hy)

theorem square_return (hT : ∀ x y : E, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ)
    {K : Submodule ℂ E} [K.HasOrthogonalProjection]
    (hs : ∀ z ∈ K, T z ∈ K) {x : E}
    (hx : T (T x) ∈ K) : T x ∈ K := by
  obtain ⟨y,hy,hxy⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := K) x
  have he : T (T (x-y)) ∈ K := by
    rw [map_sub,map_sub]
    exact K.sub_mem hx (hs _ (hs _ hy))
  have hz : T (x-y) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [hT]
    exact (K.mem_orthogonal' _).mp hxy _ he
  rw [map_sub,sub_eq_zero] at hz
  rw [hz]
  exact hs y hy

theorem power_return (hT : ∀ x y : E, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ)
    {K : Submodule ℂ E} [K.HasOrthogonalProjection]
    (hs : ∀ z ∈ K, T z ∈ K) (n : ℕ) (x : E)
    (hx : (T^n) x ∈ K) : T x ∈ K := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx
    exact hs x hx
  | succ n ih =>
    rw [pow_succ] at hx
    exact square_return hT hs (ih (T x) hx)

theorem tail_detection [CompleteSpace E]
    (hT : ∀ x y : E, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ)
    {x : E} {n : ℕ} (hx : ∀ j ≥ n, R ((T^j) x) = 0) :
    R (T x) = 0 := by
  let K := silent T R
  let _ : CompleteSpace K := (silent_closed T R).completeSpace_coe
  have he : (T^n) x ∈ K := by
    intro j
    have := hx (j+n) (Nat.le_add_left _ _)
    rw [pow_add] at this
    exact this
  have hh := power_return hT (K := K) (fun _ => silent_stable T R) n x he
  simpa using hh 0

end QV.Simul
