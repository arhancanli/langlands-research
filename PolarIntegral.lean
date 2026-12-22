import Mathlib.RepresentationTheory.Character
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
namespace QV.Polar

open Module MeasureTheory Representation

variable {G V : Type*} [Group G] [MeasurableSpace G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {μ : Measure G} {ρ : Representation ℂ G V}

/-- Integrability is imposed only on the individual matrix coefficients. -/
def CoeffInt (μ : Measure G) (ρ : Representation ℂ G V) : Prop :=
  ∀ (x : V) (f : V →ₗ[ℂ] ℂ), Integrable (fun g => f (ρ g x)) μ

omit [FiniteDimensional ℂ V] in
theorem of_continuous [TopologicalSpace G] [OpensMeasurableSpace G] [CompactSpace G]
    [IsFiniteMeasure μ] (h : ∀ (x : V) (f : V →ₗ[ℂ] ℂ), Continuous (fun g => f (ρ g x))) :
    CoeffInt μ ρ :=
  fun x f => (h x f).integrable_of_hasCompactSupport (.of_compactSpace _)

def haarMap (h : CoeffInt μ ρ) : V →ₗ[ℂ] V :=
  let b := Module.finBasis ℂ V
  { toFun := fun v => ∑ i, (∫ g, b.coord i (ρ g v) ∂μ) • b i
    map_add' := by
      intro v w
      simp only [map_add]
      simp_rw [integral_add (h v _) (h w _), add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro c v
      simp only [map_smul, RingHom.id_apply, integral_smul, Finset.smul_sum, smul_smul]
      rfl }

theorem eval_haarMap (h : CoeffInt μ ρ) (v : V) (f : V →ₗ[ℂ] ℂ) :
    f (haarMap h v) = ∫ g, f (ρ g v) ∂μ := by
  let b := Module.finBasis ℂ V
  have e (x : V) : f x = ∑ i, f (b i) * b.coord i x := by
    calc
      f x = f (∑ i, b.repr x i • b i) := by rw [b.sum_repr]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm, Basis.coord_apply]
  change f (∑ i, (∫ g, b.coord i (ρ g v) ∂μ) • b i) = _
  rw [map_sum]
  conv_rhs => enter [2,g]; rw [e]
  rw [integral_finsetSum _ (fun i _ => (h v (b.coord i)).const_mul (f (b i)))]
  simp [integral_const_mul, mul_comm]

theorem haarMap_proj [MeasurableMul G] [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (h : CoeffInt μ ρ) : LinearMap.IsProj ρ.invariants (haarMap h) := by
  let b := Module.finBasis ℂ V
  constructor
  · intro v
    refine fun g => b.ext_elem fun i => ?_
    change ((b.coord i).comp (ρ g)) (haarMap h v) = (b.coord i) (haarMap h v)
    rw [eval_haarMap, eval_haarMap]
    simpa only [map_mul, Module.End.mul_apply, LinearMap.comp_apply] using
      integral_mul_left_eq_self (μ := μ) (fun u => b.coord i (ρ u v)) g
  · intro v hv
    refine b.ext_elem fun i => ?_
    change (b.coord i) (haarMap h v) = _
    rw [eval_haarMap]
    have e : ∀ g, ρ g v = v := hv
    simp [e, Basis.coord_apply]

theorem haar_trace (h : CoeffInt μ ρ) :
    LinearMap.trace ℂ V (haarMap h) = ∫ g, ρ.character g ∂μ := by
  let b := Module.finBasis ℂ V
  simp only [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace,
    Matrix.diag_apply, LinearMap.toMatrix_apply]
  change ∑ i, b.coord i (haarMap h (b i)) = ∫ g, ∑ i, b.coord i (ρ g (b i)) ∂μ
  rw [integral_finsetSum _ (fun i _ => h (b i) (b.coord i))]
  simp_rw [eval_haarMap]

theorem character_integral [MeasurableMul G] [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (h : CoeffInt μ ρ) :
    (∫ g, ρ.character g ∂μ) = (finrank ℂ ρ.invariants : ℂ) := by
  rw [← haar_trace h, (haarMap_proj h).trace]

end QV.Polar
