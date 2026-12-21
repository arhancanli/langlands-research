import FlagSlice
import FlagGraph
import Mathlib.RingTheory.Jacobson.Ideal

/-! Removing a two-plane in Fourier inversion. The lead block and the
tail are integral at the chosen set of places. The characters are on
a compact additive quotient. The input on surviving frequencies is
the translation rule for a trace pairing, rather than its cancellation. -/
noncomputable section
open Matrix MeasureTheory
namespace QV.Flags

variable {R E I J : Type*} [CommRing R] [CommRing E]
    [Fintype I] [DecidableEq I] [Fintype J]

def smallLead (A : Matrix I I R) : Prop :=
  ∀ i j, A i j - (1 : Matrix I I R) i j ∈ Ideal.jacobson (⊥ : Ideal R)

theorem semi_unit {A : Matrix I I R} (hA : smallLead A) : IsUnit A.det := by
  let f := Ideal.Quotient.mk (Ideal.jacobson (⊥ : Ideal R))
  have h : f.mapMatrix A = 1 := by
    rw [← map_one (f.mapMatrix : Matrix I I R →+* _)]
    ext i j
    change f (A i j) = f ((1 : Matrix I I R) i j)
    rw [← sub_eq_zero,← map_sub]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hA i j)
  apply Ideal.isUnit_of_sub_one_mem_jacobson_bot
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  change f (A.det - 1) = 0
  rw [map_sub,map_one,RingHom.map_det,h,det_one,sub_self]

def phaseTrace (σ : R →+* E) (A : Matrix I I R) (T C : Matrix J I R)
    (B : Matrix I J E) : E :=
  trace ((-(B * C.map σ)) * (A.map σ) + B * (T.map σ))

omit [DecidableEq I] in
theorem phaseTrace_zero (σ : R →+* E) (A : Matrix I I R) (T C : Matrix J I R)
    (h : C * A = T) (B : Matrix I J E) : phaseTrace σ A T C B = 0 := by
  rw [phaseTrace,Matrix.neg_mul,Matrix.mul_assoc,← Matrix.map_mul,h,neg_add_cancel,trace_zero]

variable {X Y Ω : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [AddCommGroup X] [IsTopologicalAddGroup X] (μ : Measure X) [IsFiniteMeasure μ]
    [μ.IsAddRightInvariant] [μ.IsOpenPosMeasure]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν]

include μ in
theorem remove_plane (L : J → Ideal R) (σ : R →+* E)
    (ψ : E → ℂ) (hψ : ψ 0 = 1) (B : Y → Matrix I J E)
    (t : Matrix J I R → C(Y,X)) {χ : Ω → C(X,ℂ)} (h : Family χ) (f : C(X,ℂ))
    (modes : ∀ k, incompatible f (χ k) ∨
      ∃ (A : Matrix I I R) (T : Matrix J I R), smallLead A ∧ (∀ j i, T j i ∈ L j) ∧
        ∀ C x y, χ k (x + t C y) = χ k x * ψ (phaseTrace σ A T C (B y)))
    (next : ∀ C : Matrix J I R, (∀ j i, C j i ∈ L j) →
      ∀ x, (∫ y, f (x + t C y) ∂ν) = 0) : f = 0 := by
  apply modes_detect μ ν h
  intro k
  rcases modes k with bad|⟨A,T,hA,hT,hχ⟩
  · exact Or.inl bad
  have hd := slope_depth A T L hT
  refine Or.inr ⟨t (slope A T),?_,next _ hd⟩
  intro x y
  rw [hχ,phaseTrace_zero _ _ _ _ (slope_mul A T (semi_unit hA)),hψ,mul_one]

end QV.Flags
