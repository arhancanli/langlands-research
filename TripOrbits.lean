import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.FinsetOps

noncomputable section
namespace QV.Trial

variable {U : Type*}

def mass (d : U → ℕ) (z : Multiset U) : ℕ := (z.map d).sum

theorem mass_add (d : U → ℕ) (s t : Multiset U) :
    mass d (s + t) = mass d s + mass d t := by
  simp [mass]

theorem mass_mono (d : U → ℕ) {s t : Multiset U} (h : s ≤ t) :
    mass d s ≤ mass d t := by
  obtain ⟨u,rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [mass_add]
  exact Nat.le_add_right _ _

theorem mass_of_member (d : U → ℕ) {t : Multiset U} {x : U} (hx : x ∈ t) :
    d x ≤ mass d t := by
  simpa [mass] using mass_mono d (Multiset.singleton_le.mpr hx)

def common (s t : Multiset U) : Prop := ∃ u, u ∈ s ∧ u ∈ t

theorem singleton_obstruction (d : U → ℕ) {s t : Multiset U} {u : U}
    (hs : s = {u}) (hit : common s t) : mass d s ≤ mass d t := by
  obtain ⟨x,xs,xt⟩ := hit
  rw [hs] at xs ⊢
  have e : x = u := by simpa using xs
  subst x
  simpa [mass] using mass_of_member d xt

theorem three_distinct (a : U → U) (a3 : ∀ u, a (a (a u)) = u)
    {u : U} (ha : a u ≠ u) : u ≠ a u ∧ u ≠ a (a u) ∧ a u ≠ a (a u) := by
  refine ⟨Ne.symm ha, ?_, ?_⟩
  · intro e
    exact ha ((congrArg a e).trans (a3 u))
  · intro e
    exact ha (e.trans ((congrArg a e).trans (a3 u)))

theorem orbit_obstruction (d : U → ℕ) (a : U → U)
    (a3 : ∀ u, a (a (a u)) = u) (da : ∀ u, d (a u) = d u)
    {s t : Multiset U} (stable : ∀ x ∈ s, a x ∈ s)
    {u : U} (ht : t = {u}) (ha : a u ≠ u) (hit : common s t) :
    3 * mass d t ≤ mass d s := by
  obtain ⟨x,xs,xt⟩ := hit
  rw [ht] at xt ⊢
  have e : x = u := by simpa using xt
  subst x
  obtain ⟨e1,e2,e3⟩ := three_distinct a a3 ha
  let z := u ::ₘ (a u) ::ₘ (a (a u)) ::ₘ (0 : Multiset U)
  have nz : z.Nodup := by simp [z,e1,e2,e3]
  have inc : z ≤ s := by
    apply (Multiset.le_iff_subset nz).mpr
    intro y hy
    simp only [z, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact xs
    · exact stable u xs
    · exact stable _ (stable u xs)
  have eq : mass d z = 3 * mass d {u} := by
    simp [z,mass,da]
    omega
  exact eq ▸ mass_mono d inc

end QV.Trial
