import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Choose

noncomputable section
namespace QV.Adelic

open scoped commutatorElement

variable {T : Type*} [Group T]

theorem central_cancel (x y z w : T) (hz : ∀ t, Commute z t) (hw : ∀ t, Commute w t) :
    ⁅x * z, y * w⁆ = ⁅x, y⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, (hz _).commutator_eq,
      mul_one, mul_inv_cancel, one_mul, commutatorElement_mul_right_eq_mul_conj,
      (hw _).symm.commutator_eq, mul_one, mul_assoc, mul_inv_cancel, mul_one]

def PairWidth (T : Type*) [Group T] : Prop :=
  ∀ s : T, ∃ a b c d : T, ⁅a,b⁆ * ⁅c,d⁆ = s

variable {I G : Type*} {H S V : I → Type*}
  [Group G] [∀ i, Group (H i)] [∀ i, Group (S i)] [∀ i, Group (V i)]

theorem simultaneous_pair (hw : ∀ i, PairWidth (S i)) (x : ∀ i, S i) :
    ∃ a b c d : ∀ i, S i, ∀ i, ⁅a i, b i⁆ * ⁅c i, d i⁆ = x i := by
  choose a b c d hd using (fun i => hw i (x i))
  exact ⟨a,b,c,d,hd⟩

/-- A common ambient lift is allowed a different central discrepancy
at every place. The four Galois arguments are global. -/
theorem lift_pair (A : ∀ i, G →* H i) (ρ : ∀ i, G →* V i)
    (p : ∀ i, S i →* H i) (R : ∀ i, S i →* V i)
    (hl : ∀ x : ∀ i, S i, ∃ g : G, ∀ i, A i g = p i (x i))
    (hc : ∀ i g s, A i g = p i s → ∃ z, (∀ t, Commute z t) ∧ ρ i g = R i s * z)
    (hw : ∀ i, PairWidth (S i)) (x : ∀ i, S i) :
    ∃ a b c d : G, ∀ i, ρ i (⁅a,b⁆ * ⁅c,d⁆) = R i (x i) := by
  obtain ⟨u,v,y,z,h⟩ := simultaneous_pair hw x
  obtain ⟨a,ha⟩ := hl u
  obtain ⟨b,hb⟩ := hl v
  obtain ⟨c,hc'⟩ := hl y
  obtain ⟨d,hd⟩ := hl z
  refine ⟨a,b,c,d,fun i => ?_⟩
  obtain ⟨za,hza,eza⟩ := hc i a _ (ha i)
  obtain ⟨zb,hzb,ezb⟩ := hc i b _ (hb i)
  obtain ⟨zc,hzc,ezc⟩ := hc i c _ (hc' i)
  obtain ⟨zd,hzd,ezd⟩ := hc i d _ (hd i)
  rw [map_mul, map_commutatorElement, map_commutatorElement, eza, ezb, ezc, ezd,
    central_cancel _ _ _ _ hza hzb, central_cancel _ _ _ _ hzc hzd,
    ← map_commutatorElement, ← map_commutatorElement, ← map_mul, h]

theorem width_surjective {U : Type*} [Group U] (p : T →* U) (hp : Function.Surjective p)
    (h : PairWidth T) : PairWidth U := by
  intro u
  obtain ⟨t,rfl⟩ := hp u
  obtain ⟨a,b,c,d,e⟩ := h t
  exact ⟨p a,p b,p c,p d,by rw [← map_commutatorElement, ← map_commutatorElement, ← map_mul,e]⟩

end QV.Adelic
