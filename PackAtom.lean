import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-! Finite fibers of the projective multiset on a torus with a
fixed determinant. For each Levi block only one entry is needed. -/
noncomputable section
namespace QV.Packets
open MeasureTheory Polynomial

theorem power_finite {n : ℕ} (hn : 0 < n) (d : ℂ) :
    {x : ℂ | x^n = d}.Finite := by
  apply (nthRootsFinset n d).finite_toSet.subset
  intro x h
  exact (mem_nthRootsFinset hn d).mpr h

theorem block_finite {m : ℕ} (hm : 0 < m) {B : Set ℂ} (hB : B.Finite)
    (c a : ℂ) (ha : a ≠ 0) :
    {x : ℂ | ∃ b ∈ B, x^m * a = c*b}.Finite := by
  have hh : (⋃ b ∈ B, {x : ℂ | x^m = c*b/a}).Finite :=
    hB.biUnion fun b _ => power_finite hm _
  apply hh.subset
  rintro x ⟨b,hb,he⟩
  exact Set.mem_biUnion hb ((eq_div_iff ha).mpr he)

variable {I : Type*} [Finite I] {m n : ℕ} {B : Set ℂ} {a : I → ℂ}

def projectiveTest (m n : ℕ) (B : Set ℂ) (a : I → ℂ) (d : ℂ) (z : I → ℂ) :=
  ∃ c : ℂ, c^n = d ∧ ∀ i, ∃ b ∈ B, z i ^ m * a i = c*b

theorem projective_finite (hm : 0 < m) (hn : 0 < n)
    (hB : B.Finite) (ha : ∀ i, a i ≠ 0) (d : ℂ) :
    {z : I → ℂ | projectiveTest m n B a d z}.Finite := by
  let s : ℂ → I → Set ℂ := fun c i => {x | ∃ b ∈ B, x^m * a i = c*b}
  have hs : ∀ c i, (s c i).Finite :=
    fun c i => block_finite hm hB c _ (ha i)
  have ht : (⋃ c ∈ {c : ℂ | c^n = d}, {z : I → ℂ | ∀ i, z i ∈ s c i}).Finite :=
    (power_finite hn d).biUnion fun c _ => Set.Finite.pi' (hs c)
  apply ht.subset
  rintro z ⟨c,hc,h⟩
  exact Set.mem_biUnion (show c ∈ {c : ℂ | c^n = d} from hc) h

theorem atom_null (hm : 0 < m) (hn : 0 < n)
    (hB : B.Finite) (ha : ∀ i, a i ≠ 0) (d : ℂ)
    [MeasurableSpace (I → ℂ)] (μ : Measure (I → ℂ)) [NullSingletonClass μ] :
    μ {z | projectiveTest m n B a d z} = 0 :=
  (projective_finite hm hn hB ha d).measure_zero μ

theorem atom_ae_zero (hm : 0 < m) (hn : 0 < n)
    (hB : B.Finite) (ha : ∀ i, a i ≠ 0) (d : ℂ)
    [MeasurableSpace (I → ℂ)] (μ : Measure (I → ℂ)) [NullSingletonClass μ]
    {V : Type*} [Zero V] (f : (I → ℂ) → V)
    (hs : ∀ᵐ z ∂μ, f z ≠ 0 → projectiveTest m n B a d z) :
    ∀ᵐ z ∂μ, f z = 0 := by
  have he : ∀ᵐ z ∂μ, ¬ projectiveTest m n B a d z :=
    ae_iff.mpr (by simpa only [not_not] using atom_null hm hn hB ha d μ)
  exact (hs.and he).mono (fun _ h => by_contra fun hh => h.2 (h.1 hh))

end QV.Packets
