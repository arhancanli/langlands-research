import MeshOrbit
import TransferLocal

/-! A linear functional detects at least one fixed residue class. In the
application one uses a Laurent coefficient on a finite-dimensional space of
local vectors. The two scalar local identities remain explicit assumptions. -/
noncomputable section
open Finset QV.Transfer
namespace QV.Mesh

theorem scalar_detect {c p a b z t d : ℂ} (hc : c ≠ 0) (ht : t ≠ 0)
    (hp : p - 1 ≠ 0) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hz : 1 < ‖p*z‖)
    (hd : (a*b*p*z^2) * d = c * (1-p/(p-1)*euler a b z) * t) :
    c * t - d ≠ 0 := by
  rw [Ne, sub_eq_zero]
  intro he
  have h : ((a*b*p*z^2) - (1-p/(p-1)*euler a b z)) * c * t = 0 := by
    calc
      _ = (a*b*p*z^2)*(c*t)-c*(1-p/(p-1)*euler a b z)*t := by ring
      _ = 0 := by rw [he,hd,sub_self]
  exact (mul_ne_zero (mul_ne_zero (local_ne hp ha hb hz) hc) ht) h

variable {p E : ℕ} [hp : Fact p.Prime] (H : ℕ)
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem detects (ho : Odd p) (hE : 1 < E) (hd : p ∣ E-1) (hu : ¬p ∣ E)
    {k : ZMod (p^(H+1))} (hk : IsUnit k)
    (Y : ZMod (p^(H+1)) → V) (L : V →ₗ[ℂ] ℂ)
    (S : Set (ZMod (p^(H+1)))ˣ)
    (hs : ∀ v : (ZMod (p^(H+1)))ˣ, ∃ u ∈ S,
      (↑(E-1) : ZMod (p^(H+1))) ∣ v.val - u.val)
    (hn : L (orbit Y 0) - L (orbit Y ((p^H : ℕ) : ZMod (p^(H+1)))) ≠ 0) :
    ∃ u ∈ S, L (block k (coord E) Y u) ≠ 0 := by
  by_contra! hn'
  have hg (v : (ZMod (p^(H+1)))ˣ) : L (block k (coord E) Y v) = 0 := by
    obtain ⟨u,hu',h⟩ := hs v
    rw [block_congr H ho hE hd hu k Y h]
    exact hn' u hu'
  have he := congrArg L (avg_power H ho hE hd hu hk Y)
  change L (∑ u, block k (coord E) Y u) = _ at he
  simp only [map_sum,hg,sum_const_zero,map_smul,map_sub,smul_eq_mul] at he
  exact (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero))) hn)
    he.symm

theorem detects_local (ho : Odd p) (hE : 1 < E) (hd : p ∣ E-1) (hu : ¬p ∣ E)
    {k : ZMod (p^(H+1))} (hk : IsUnit k)
    (Y : ZMod (p^(H+1)) → V) (L : V →ₗ[ℂ] ℂ)
    (S : Set (ZMod (p^(H+1)))ˣ)
    (hs : ∀ v : (ZMod (p^(H+1)))ˣ, ∃ u ∈ S,
      (↑(E-1) : ZMod (p^(H+1))) ∣ v.val - u.val)
    {c a b z t : ℂ} (hc : c ≠ 0) (ht : t ≠ 0)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hz : 1 < ‖(p:ℂ)*z‖)
    (h0 : L (orbit Y 0) = c*t)
    (hδ : (a*b*p*z^2) * L (orbit Y ((p^H : ℕ) : ZMod (p^(H+1)))) =
      c * (1-p/((p:ℂ)-1)*euler a b z)*t) :
    ∃ u ∈ S, L (block k (coord E) Y u) ≠ 0 := by
  apply detects H ho hE hd hu hk Y L S hs
  rw [h0]
  have hx : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.out.ne_one)
  exact scalar_detect hc ht hx ha hb hz hδ

end QV.Mesh
