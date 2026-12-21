import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Module

/-! The local projector in a finite quotient. All representation maps
are linear endomorphisms. The trace of a test functional on a vector
is computed before and after the unnormalized average. -/
noncomputable section
open Finset
open scoped Classical
namespace QV.Flags

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {N L : Subgroup G} [Fintype N] (ρ : G →* Module.End ℂ V) (χ : N →* ℂ)

def fold (w : V) : V := ∑ n : N, (χ n)⁻¹ • ρ n.val w

omit [Fintype N] in
theorem weight_ne (n : N) : χ n ≠ 0 := (Group.isUnit n).map χ |>.ne_zero

theorem fold_eigen (w : V) (m : N) :
    ρ m.val (fold ρ χ w) = χ m • fold ρ χ w := by
  unfold fold
  rw [map_sum, smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft m) _ _ fun n => ?_
  rw [map_smul]
  change (χ n)⁻¹ • (ρ m.val * ρ n.val) w = χ m • ((χ (m*n))⁻¹ • ρ (m*n).val w)
  rw [← map_mul,map_mul χ,smul_smul,mul_inv,mul_inv_cancel_left₀ (weight_ne χ m)]
  rfl

omit [Fintype N] in
theorem orbit_inj (hd : Disjoint N L) (k : G) (p : N → N) (l : N → L)
    (hp : ∀ n : N, k * n.val = (p n).val * (l n).val) : Function.Injective p := by
  intro a b hab
  have hh : a.val⁻¹ * b.val = (l a).val⁻¹ * (l b).val := by
    calc
      _ = (k * a.val)⁻¹ * (k * b.val) := by simp [mul_assoc]
      _ = _ := by rw [hp,hp,hab]; simp [mul_assoc]
  have ha : a.val⁻¹ * b.val ∈ N ⊓ L :=
    ⟨N.mul_mem (N.inv_mem a.property) b.property,
      hh.symm ▸ L.mul_mem (L.inv_mem (l a).property) (l b).property⟩
  rw [disjoint_iff.mp hd, Subgroup.mem_bot] at ha
  exact Subtype.ext (inv_mul_eq_one.mp ha)

theorem fold_fixed (hd : Disjoint N L) (w : V) (k : G)
    (hw : ∀ l : L, ρ l.val w = w)
    (hp : ∀ n : N, ∃ m : N, ∃ l : L, k * n.val = m.val * l.val ∧ χ m = χ n) :
    ρ k (fold ρ χ w) = fold ρ χ w := by
  choose p l h hχ using hp
  let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp (orbit_inj hd k p l h))
  unfold fold
  rw [map_sum]
  refine Fintype.sum_equiv e _ _ fun n => ?_
  rw [map_smul]
  change (χ n)⁻¹ • (ρ k * ρ n.val) w = (χ (p n))⁻¹ • ρ (p n).val w
  rw [← map_mul, h, map_mul, Module.End.mul_apply, hw, hχ]

theorem fold_zero (w : V) (F : V →ₗ[ℂ] ℂ) (φ : N →* ℂ)
    (hf : ∀ n : N, ∀ v : V, F (ρ n.val v) = φ n * F v) (hz : F w = 0) :
    F (fold ρ χ w) = 0 := by
  simp [fold,hf,hz]

theorem wrong_character (w : V) (F : V →ₗ[ℂ] ℂ) (φ : N →* ℂ)
    (hf : ∀ n : N, ∀ v : V, F (ρ n.val v) = φ n * F v) (hne : χ ≠ φ) :
    F (fold ρ χ w) = 0 := by
  obtain ⟨n,hn⟩ := Function.ne_iff.mp (show (⇑χ : N → ℂ) ≠ ⇑φ from
    fun h => hne (DFunLike.coe_injective h))
  have hh := hf n (fold ρ χ w)
  rw [fold_eigen,map_smul,smul_eq_mul] at hh
  exact (mul_eq_mul_right_iff.mp hh).resolve_left hn

theorem detected (w : V) (F : V →ₗ[ℂ] ℂ) (s : Finset N)
    (hf : ∀ n : N, F (ρ n.val w) = if n ∈ s then χ n else 0) :
    F (fold ρ χ w) = (s.card : ℂ) := by
  unfold fold
  rw [map_sum]
  have hh : ∀ n : N, F ((χ n)⁻¹ • ρ n.val w) = if n ∈ s then (1 : ℂ) else 0 := by
    intro n
    rw [map_smul,hf,smul_eq_mul]
    split_ifs <;> simp [weight_ne]
  simp [hh]

theorem survives (w : V) (F : V →ₗ[ℂ] ℂ) (s : Finset N) (hs : s.Nonempty)
    (hf : ∀ n : N, F (ρ n.val w) = if n ∈ s then χ n else 0) :
    fold ρ χ w ≠ 0 := by
  intro hz
  have h := detected ρ χ w F s hf
  rw [hz,map_zero] at h
  exact (Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne' : (s.card:ℂ) ≠ 0) h.symm

end QV.Flags
