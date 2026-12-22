import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.Pointwise

noncomputable section
namespace QV.Adelic

open scoped Pointwise Topology
open Set

variable {G : Type*} [Group G] {S : Set G}

theorem inverse_word (hi : ∀ x ∈ S, x⁻¹ ∈ S) {n : ℕ} {x : G} (hx : x ∈ S ^ n) :
    x⁻¹ ∈ S ^ n := by
  induction n generalizing x with
  | zero =>
    have he : x = 1 := by simpa using hx
    simp [he]
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
    rw [mul_inv_rev, pow_succ']
    exact mul_mem_mul (hi b hb) (ih ha)

def words (S : Set G) (hi : ∀ x ∈ S, x⁻¹ ∈ S) : Subgroup G where
  carrier := {x | ∃ n : ℕ, x ∈ S ^ n}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro x y ⟨m,h⟩ ⟨n,g⟩
    exact ⟨m+n, pow_add S m n ▸ mul_mem_mul h g⟩
  inv_mem' := by
    rintro x ⟨m,h⟩
    exact ⟨m, inverse_word hi h⟩

theorem words_le (hi : ∀ x ∈ S, x⁻¹ ∈ S) (K : Subgroup G) (h : S ⊆ K) :
    words S hi ≤ K := by
  rintro x ⟨n, hx⟩
  induction n generalizing x with
  | zero =>
    have he : x = 1 := by simpa using hx
    exact he.symm ▸ K.one_mem
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
    exact K.mul_mem (ih ha) (h hb)

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem word_interiors (hi : ∀ x ∈ S, x⁻¹ ∈ S) (hu : S ^ 2 ∈ 𝓝 (1 : G)) :
    ↑(words S hi) ⊆ ⋃ n : ℕ, interior (S ^ n) := by
  rintro x ⟨m,h⟩
  refine mem_iUnion.mpr ⟨m+2, mem_interior_iff_mem_nhds.mpr ?_⟩
  rw [pow_add]
  exact Filter.mem_of_superset (singleton_mul_mem_nhds_of_nhds_one x hu)
    (Set.mul_subset_mul (singleton_subset_iff.mpr h) Subset.rfl)

/-- A symmetric word set containing the identity, bounded by a compact
subgroup and whose square contains a neighbourhood, has finite width. -/
theorem compact_width (hi : ∀ x ∈ S, x⁻¹ ∈ S) (he : 1 ∈ S)
    (hu : S ^ 2 ∈ 𝓝 (1 : G)) (K : Subgroup G) (hk : IsCompact (K : Set G)) (hs : S ⊆ K) :
    IsOpen (words S hi : Set G) ∧ ∃ n : ℕ, S ^ n = ↑(words S hi) := by
  have ho := (words S hi).isOpen_of_mem_nhds
    (Filter.mem_of_superset hu (show S ^ 2 ⊆ ↑(words S hi) from fun _ hx => ⟨2,hx⟩))
  refine ⟨ho, ?_⟩
  have hc := hk.of_isClosed_subset ((words S hi).isClosed_of_isOpen ho) (words_le hi K hs)
  obtain ⟨n, hn⟩ := hc.elim_directed_cover (fun n : ℕ => interior (S ^ n))
    (fun _ => isOpen_interior) (word_interiors hi hu)
    (Monotone.directed_le (fun _ _ h => interior_mono (pow_subset_pow_right he h)))
  exact ⟨n, Subset.antisymm (fun _ hx => ⟨n,hx⟩) (hn.trans interior_subset)⟩

end QV.Adelic
