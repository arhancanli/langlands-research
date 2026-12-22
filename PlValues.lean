import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Continuous interpolation with a prescribed central character.
All the finite translates used below are taken on the compact
twisted conjugacy quotient. -/
noncomputable section
open Finset
namespace QV.Plancherel
variable {I Z X : Type*} [Fintype I] [TopologicalSpace X] [T2Space X] [NormalSpace X]

theorem separate_points (a : I → X) (ha : Function.Injective a) (i : I) :
    ∃ f : X → ℝ, Continuous f ∧ f (a i) = 1 ∧ ∀ j, j ≠ i → f (a j) = 0 := by
  let A := a '' {j | j ≠ i}
  have hc : IsClosed A := ((Set.toFinite _).image a).isClosed
  have hd : Disjoint A {a i} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨j, hj, h⟩
    exact hj (ha h)
  obtain ⟨f, h₀, h₁, -⟩ :=
    exists_continuous_zero_one_of_isClosed hc isClosed_singleton hd
  exact ⟨f, f.continuous, h₁ (Set.mem_singleton _), fun j h => h₀ ⟨j, h, rfl⟩⟩

theorem continuous_values (a : I → X) (ha : Function.Injective a) (v : I → ℂ) :
    ∃ f : X → ℂ, Continuous f ∧ ∀ i, f (a i) = v i := by
  classical
  choose u hu hu₁ hu₀ using separate_points a ha
  refine ⟨fun x => ∑ i, (u i x : ℂ) * v i, ?_, ?_⟩
  · exact continuous_finsetSum _ fun i _ =>
      (Complex.continuous_ofReal.comp (hu i)).mul continuous_const
  · intro i
    change (∑ j, (u j (a i) : ℂ) * v j) = v i
    rw [sum_eq_single i]
    · simp [hu₁]
    · intro j _ hji
      simp [hu₀ j i (Ne.symm hji)]
    · simp

variable [Group Z] [Fintype Z] [MulAction Z X] [ContinuousConstSMul Z X]

def character_sum (χ : Z →* ℂ) (f : X → ℂ) (x : X) : ℂ :=
  ∑ g : Z, χ g * f (g • x)

omit [TopologicalSpace X] [T2Space X] [NormalSpace X] [ContinuousConstSMul Z X] in
theorem character_law (χ : Z →* ℂ) (f : X → ℂ) (z : Z) (x : X) :
    χ z * character_sum χ f (z • x) = character_sum χ f x := by
  unfold character_sum
  rw [Finset.mul_sum]
  calc
    _ = ∑ g : Z, χ (g * z) * f ((g * z) • x) := by
      refine sum_congr rfl fun g _ => ?_
      rw [map_mul, mul_smul, ← mul_assoc, mul_comm (χ z)]
    _ = _ := Equiv.sum_comp (Equiv.mulRight z) (fun g : Z => χ g * f (g • x))

theorem central_interpolation (a : I → X)
    (ha : Function.Injective (fun p : Z × I => p.1 • a p.2))
    (χ : Z →* ℂ) (v : I → ℂ) :
    ∃ f : X → ℂ, Continuous f ∧ (∀ z x, χ z * f (z • x) = f x) ∧ ∀ i, f (a i) = v i := by
  classical
  obtain ⟨u, hu, hv⟩ := continuous_values _ ha
    (fun p => if p.1 = 1 then v p.2 else 0)
  refine ⟨character_sum χ u, ?_, character_law χ u, ?_⟩
  · exact continuous_finsetSum _ fun g _ =>
      continuous_const.mul (hu.comp (continuous_const_smul g))
  · intro i
    unfold character_sum
    rw [sum_eq_single (1 : Z)]
    · simpa using hv (1, i)
    · intro g _ hg
      have hz : u (g • a i) = 0 := by simpa [hg] using hv (g, i)
      rw [hz, mul_zero]
    · simp

end QV.Plancherel
