import Mathlib.LinearAlgebra.Trace

/-! Iterated commutators and the torsion supported at a point.
    S represents the operators of multiplication by the maximal ideal. -/
noncomputable section
namespace QV.Pure
open Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def layers (S : Set (End k V)) : ℕ → Submodule k V
  | 0 => ⊥
  | n+1 => ⨅ a ∈ S, (layers S n).comap a

def hasOrder (S : Set (End k V)) : ℕ → End k V → Prop
  | 0, P => ∀ a ∈ S, a * P - P * a = 0
  | d+1, P => ∀ a ∈ S, hasOrder S d (a * P - P * a)

variable {S : Set (End k V)} {b d : ℕ} {P : End k V} {v : V}

theorem layer_step : v ∈ layers S (b+1) ↔ ∀ a ∈ S, a v ∈ layers S b := by
  simp only [layers, Submodule.mem_iInf, Submodule.mem_comap]

theorem layer_up (h : v ∈ layers S b) : v ∈ layers S (b+1) := by
  induction b generalizing v with
  | zero =>
    have : v = 0 := by simpa [layers] using h
    rw [this]
    exact Submodule.zero_mem _
  | succ n ih =>
    exact layer_step.mpr fun a ha => ih (layer_step.mp h a ha)

theorem order_zero (hP : hasOrder S 0 P) (hv : v ∈ layers S b) :
    P v ∈ layers S b := by
  induction b generalizing v with
  | zero =>
    have : v = 0 := by simpa [layers] using hv
    rw [this,map_zero]
    exact Submodule.zero_mem _
  | succ b ih =>
    rw [hasOrder] at hP
    apply layer_step.mpr
    intro a ha
    rw [← Module.End.mul_apply, sub_eq_zero.mp (hP a ha), Module.End.mul_apply]
    exact ih (layer_step.mp hv a ha)

theorem differential (hP : hasOrder S d P) (hv : v ∈ layers S b) :
    P v ∈ layers S (b+d) := by
  induction d generalizing b v P with
  | zero => exact order_zero hP hv
  | succ d ih =>
    rw [hasOrder] at hP
    induction b generalizing v with
    | zero =>
      have : v = 0 := by simpa [layers] using hv
      rw [this,map_zero]
      exact Submodule.zero_mem _
    | succ b hb =>
      rw [Nat.succ_add]
      apply layer_step.mpr
      intro a ha
      have h₁ := ih (hP a ha) hv
      rw [Nat.succ_add] at h₁
      have h₂ := hb (layer_step.mp hv a ha)
      have hu := Submodule.add_mem _ h₁ h₂
      simpa only [Nat.add_succ, LinearMap.sub_apply, Module.End.mul_apply, sub_add_cancel] using hu

theorem no_weyl [CharZero k] [FiniteDimensional k V] [Nontrivial V]
    (P X : End k V) (h : P*X-X*P=1) : False := by
  have hh := congrArg (LinearMap.trace k V) h
  rw [map_sub,LinearMap.trace_mul_comm,sub_self,LinearMap.trace_one] at hh
  exact (Nat.cast_ne_zero.mpr (Module.finrank_pos (R:=k) (M:=V)).ne') hh.symm

end QV.Pure
