import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Orbit transport and the measurable fundamental domain for a countable
group whose translates of each level overlap for only finitely many twists. -/
noncomputable section
open Set MulAction
namespace QV.TypeA

variable {L X : Type*} [Group L] [MulAction L X]

def arrows (x : X) (a b : L) :
    stabilizer L x ≃ {l : L | l • (b • x) = a • x} where
  toFun h := ⟨a * h.1 * b⁻¹, by
    rw [Set.mem_ofPred_eq,mul_smul,inv_smul_smul,mul_smul,mem_stabilizer_iff.mp h.2]⟩
  invFun l := ⟨a⁻¹ * l.1 * b, by
    rw [mem_stabilizer_iff,mul_smul,mul_smul,l.2,inv_smul_smul]⟩
  left_inv h := Subtype.ext (by simp [mul_assoc])
  right_inv l := Subtype.ext (by simp [mul_assoc])

theorem arrows_between (x : X) (a b : L) (l : L) :
    l • (b • x) = a • x ↔ a⁻¹ * l * b ∈ stabilizer L x := by
  rw [mem_stabilizer_iff,mul_smul,mul_smul,inv_smul_eq_iff]

variable (r : X → ℕ) (c : X → ℝ)

def domain (L : Type*) [Group L] [MulAction L X] : Set X :=
  {x | ∀ l : L, r x < r (l • x) ∨ (r x = r (l • x) ∧ c x ≤ c (l • x))}

theorem domain_unique (hc : Function.Injective c)
    {x : X} (l : L) (hx : x ∈ domain r c L)
    (hy : l • x ∈ domain r c L) : l • x = x := by
  have h := hy l⁻¹
  rw [inv_smul_smul] at h
  rcases hx l with h₁|⟨h₁,h₂⟩ <;> rcases h with h₃|⟨h₃,h₄⟩
  · exact (not_lt_of_ge h₁.le h₃).elim
  · exact (h₁.ne h₃.symm).elim
  · exact (h₃.ne h₁.symm).elim
  · exact hc (le_antisymm h₄ h₂)

def overlap (L : Type*) [Group L] [MulAction L X] (n : ℕ) : Set L :=
  {l | ∃ x, r x ≤ n ∧ r (l • x) ≤ n}

theorem finite_stabilizer (h : ∀ n : ℕ, (overlap r L n).Finite) (x : X) :
    (stabilizer L x : Set L).Finite := by
  apply (h (r x)).subset
  intro l hl
  exact ⟨x,le_rfl,by rw [mem_stabilizer_iff.mp hl]⟩

theorem level_finite (h : ∀ n : ℕ, (overlap r L n).Finite) (x : X) (n : ℕ) :
    {l : L | r (l • x) ≤ n}.Finite := by
  apply (h (max (r x) n)).subset
  exact fun l hl => ⟨x,le_max_left _ _,le_trans hl (le_max_right _ _)⟩

theorem domain_exists (h : ∀ n : ℕ, (overlap r L n).Finite) (x : X) :
    ∃ l : L, l • x ∈ domain r c L := by
  classical
  let p := fun n => ∃ l : L, r (l • x) = n
  have hp : ∃ n, p n := ⟨_,1,rfl⟩
  let n := Nat.find hp
  have hm : ∀ l : L, n ≤ r (l • x) := fun l => Nat.find_min' hp ⟨l,rfl⟩
  obtain ⟨l,hl⟩ := Nat.find_spec hp
  let S := {a : L | r (a • x) ≤ n}
  have hf : S.Finite := level_finite r h x n
  have hn : S.Nonempty := ⟨l,hl.le⟩
  obtain ⟨b,hb,hmin⟩ := Set.exists_min_image S (fun a => c (a • x)) hf hn
  refine ⟨b,fun a => ?_⟩
  rw [← mul_smul]
  rcases lt_or_eq_of_le (le_trans (show r (b • x) ≤ n from hb) (hm (a*b))) with h₁|h₁
  · exact Or.inl h₁
  refine Or.inr ⟨h₁,?_⟩
  exact hmin (a*b) (le_trans h₁.ge hb)

theorem domain_measurable [Countable L] [MeasurableSpace X]
    (hr : Measurable r) (hc : Measurable c)
    (ha : ∀ l : L, Measurable (fun x : X => l • x)) :
    MeasurableSet (domain r c L) := by
  unfold domain
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun l => ?_
  exact (measurableSet_lt hr (hr.comp (ha l))).union
    ((measurableSet_eq_fun hr (hr.comp (ha l))).inter (measurableSet_le hc (hc.comp (ha l))))

end QV.TypeA
