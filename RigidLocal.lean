import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Choose

/-! Two topological steps. A product identity on dense characters
separates into local constants. An open quotient onto a compact
space admits a compact set meeting all its fibers. -/
namespace QV.Rigidity
open Finset Function
variable {ι A G : Type} {E : ι → Type} [Fintype ι]
  [∀ i, TopologicalSpace (E i)] [TopologicalSpace G] [CommGroup G]
  [ContinuousMul G] [T2Space G]

theorem product_extension (r : A → ∀ i, E i) (hr : DenseRange r)
    (f : ∀ i, E i → G) (hf : ∀ i, Continuous (f i))
    (he : ∀ a, (∏ i, f i (r a i)) = 1) (x : ∀ i, E i) :
    (∏ i, f i (x i)) = 1 := by
  have hc : Continuous (fun x : ∀ i, E i => ∏ i, f i (x i)) :=
    continuous_finsetProd _ fun i _ => (hf i).comp (continuous_apply i)
  exact hr.induction_on (p := fun y => (∏ i, f i (y i)) = 1)
    x (isClosed_eq hc continuous_const) he

theorem factor_constant (r : A → ∀ i, E i) (hr : DenseRange r)
    (f : ∀ i, E i → G) (hf : ∀ i, Continuous (f i))
    (he : ∀ a, (∏ i, f i (r a i)) = 1) (b : ∀ i, E i) (i : ι) (x : E i) :
    f i x = f i (b i) := by
  classical
  have h₁ := product_extension r hr f hf he (update b i x)
  have h₂ := product_extension r hr f hf he b
  rw [← mul_prod_erase _ _ (mem_univ i),update_self] at h₁
  rw [← mul_prod_erase _ _ (mem_univ i)] at h₂
  have hu : (∏ j ∈ univ.erase i, f j (update b i x j)) =
      ∏ j ∈ univ.erase i, f j (b j) :=
    prod_congr rfl (fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])
  rw [hu] at h₁
  exact mul_right_cancel (h₁.trans h₂.symm)

variable {X Y : Type} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
  [TopologicalSpace Y] [CompactSpace Y]

theorem compact_lift (q : X → Y) (ho : IsOpenMap q) (hs : Surjective q) :
    ∃ C : Set X, IsCompact C ∧ ∀ y : Y, ∃ x ∈ C, q x = y := by
  choose K hc hk using fun x : X => exists_compact_mem_nhds x
  let U (x : X) := q '' interior (K x)
  have hu : ∀ x, IsOpen (U x) := fun _ => ho _ isOpen_interior
  have cover : Set.univ ⊆ ⋃ x, U x := by
    intro y _
    obtain ⟨x,rfl⟩ := hs y
    exact Set.mem_iUnion.mpr ⟨x,x,mem_interior_iff_mem_nhds.mpr (hk x),rfl⟩
  obtain ⟨s,hs'⟩ := isCompact_univ.elim_finite_subcover U hu cover
  refine ⟨⋃ x ∈ s, K x, s.isCompact_biUnion (fun x _ => hc x),?_⟩
  intro y
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hs' (Set.mem_univ y))
  obtain ⟨hm,z,hz,he⟩ := Set.mem_iUnion.mp hx
  exact ⟨z,Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hm,interior_subset hz⟩⟩,he⟩

theorem compact_twist [Group X] [Group Y] (q : X →* Y)
    (ho : IsOpenMap q) (hs : Surjective q) :
    ∃ C : Set X, IsCompact C ∧ ∀ x : X, ∃ a : X, q a = 1 ∧ ∃ c ∈ C, x = a*c := by
  obtain ⟨C,hC,hq⟩ := compact_lift q ho hs
  refine ⟨C,hC,fun x => ?_⟩
  obtain ⟨c,hc,he⟩ := hq (q x)
  exact ⟨x*c⁻¹,by simp [he],c,hc,by simp⟩

end QV.Rigidity
