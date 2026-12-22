import EhTower

/-! Consecutive blocks with a final index chosen only after all
layers are handled. The category and the actions may vary with that index. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace QV.Enhancement
universe v u

variable {D : ℕ → Type u} [∀ n, Category.{v} (D n)]
    [∀ n, Preadditive (D n)] [∀ n, HasZeroObject (D n)]
    [∀ n, HasShift (D n) ℤ]
    [∀ n (i : ℤ), Functor.Additive (shiftFunctor (D n) i)]
    [∀ n, Pretriangulated (D n)]

/-- The threshold is uniform over all sufficiently long lists of places. -/
def UniformBlock (T : ∀ n, ℕ → Test (D n)) (X : ∀ n, D n) : Prop :=
  ∀ a : ℕ, ∃ b, a < b ∧ ∀ n ≥ b,
    ∃ v, Run (T n) a b v ∧ v.η.app (X n) = 0

theorem block_triangle (T : ∀ n, ℕ → Test (D n))
    (Δ : ∀ n, Triangle (D n)) (ht : ∀ n, Δ n ∈ distTriang (D n))
    (lo : UniformBlock T (fun n => (Δ n).obj₁))
    (hi : UniformBlock T (fun n => (Δ n).obj₃)) :
    UniformBlock T (fun n => (Δ n).obj₂) := by
  intro a
  obtain ⟨b, hab, top⟩ := hi a
  obtain ⟨c, hbc, low⟩ := lo b
  refine ⟨c, lt_trans hab hbc, fun n hn => ?_⟩
  obtain ⟨v, hv, kv⟩ := top n (hbc.le.trans hn)
  obtain ⟨w, hw, kw⟩ := low n hn
  exact ⟨v.follow w, hv.join hw, kill_triangle (Δ n) (ht n) v w kv kw⟩

inductive FamilyTower (P : (∀ n, D n) → Prop) : (∀ n, D n) → Prop
  | layer (X : ∀ n, D n) : P X → FamilyTower P X
  | extension (Δ : ∀ n, Triangle (D n)) (ht : ∀ n, Δ n ∈ distTriang (D n)) :
      FamilyTower P (fun n => (Δ n).obj₁) → FamilyTower P (fun n => (Δ n).obj₃) →
      FamilyTower P (fun n => (Δ n).obj₂)

theorem family_block (T : ∀ n, ℕ → Test (D n))
    (P : (∀ n, D n) → Prop) (hP : ∀ X, P X → UniformBlock T X)
    {K : ∀ n, D n} (hK : FamilyTower P K) : UniformBlock T K := by
  induction hK with
  | layer X h => exact hP X h
  | extension Δ ht _ _ ih jh => exact block_triangle T Δ ht ih jh

theorem common_final_index (T : ∀ n, ℕ → Test (D n))
    (P : (∀ n, D n) → Prop) (hP : ∀ X, P X → UniformBlock T X)
    {K : ∀ n, D n} (hK : FamilyTower P K) :
    ∃ n : ℕ, 0 < n ∧ ∃ v, Run (T n) 0 n v ∧ v.η.app (K n) = 0 := by
  obtain ⟨n, hn, hv⟩ := family_block T P hP hK 0
  exact ⟨n, hn, hv n le_rfl⟩

end QV.Enhancement
