import PureOperators

noncomputable section
namespace QV.Pure
open Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {S : Set (End k V)} {P X : End k V}

def pointSpace (S : Set (End k V)) := ⨆ b, layers S b

theorem increasing (S : Set (End k V)) : Monotone (layers S) :=
  monotone_nat_of_le_succ (fun _ _ h => layer_up h)

theorem mem_point {v : V} :
    v ∈ pointSpace S ↔ ∃ b, v ∈ layers S b := by
  unfold pointSpace
  exact Submodule.mem_iSup_of_directed (layers S) (increasing S).directed_le

theorem point_stable {d : ℕ} (hP : hasOrder S d P) {v : V} (hv : v ∈ pointSpace S) :
    P v ∈ pointSpace S := by
  obtain ⟨b,hb⟩ := mem_point.mp hv
  exact mem_point.mpr ⟨b+d, differential hP hb⟩

theorem restrict_commutes {W : Submodule k V}
    (hP : ∀ v ∈ W, P v ∈ W) (hX : ∀ v ∈ W, X v ∈ W)
    (h : ∀ v ∈ W, P (X v) - X (P v) = v) :
    P.restrict hP * X.restrict hX - X.restrict hX * P.restrict hP = 1 := by
  ext v
  exact h v v.property

theorem point_zero [CharZero k] [FiniteDimensional k (pointSpace S)]
    {d e : ℕ} (hP : hasOrder S d P) (hX : hasOrder S e X)
    (hw : ∀ v ∈ pointSpace S, P (X v) - X (P v) = v) :
    pointSpace S = ⊥ := by
  by_contra hn
  have : Nontrivial (pointSpace S) := Submodule.nontrivial_iff_ne_bot.mpr hn
  have h := restrict_commutes (fun _ hv => point_stable hP hv)
      (fun _ hv => point_stable hX hv) hw
  exact no_weyl _ _ h

theorem no_line [CharZero k] [FiniteDimensional k (pointSpace S)]
    {d e : ℕ} (hP : hasOrder S d P) (hX : hasOrder S e X)
    (hw : ∀ v ∈ pointSpace S, P (X v) - X (P v) = v)
    {v : V} (hv : ∀ a ∈ S, a v = 0) : v = 0 := by
  have h : v ∈ pointSpace S :=
    mem_point.mpr ⟨0+1, layer_step.mpr fun a ha => (hv a ha) ▸ Submodule.zero_mem _⟩
  rwa [point_zero hP hX hw,Submodule.mem_bot] at h

end QV.Pure
