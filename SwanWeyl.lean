import SwanGauss
import Mathlib.LinearAlgebra.Matrix.Notation

/-! The rank two propagation step. The Kirillov functional equation
and the choice of shell enter as hypotheses. We check the matrix
identity, cancellation, and extraction of every high unit type. -/

noncomputable section
namespace QV.Swan

theorem weyl_matrix {K : Type*} [Field K] {z : K} (hz : z ≠ 0) :
    let w : Matrix (Fin 2) (Fin 2) K := !![0,-1;1,0]
    let n : K → Matrix (Fin 2) (Fin 2) K := fun x => !![1,x;0,1]
    w * n z * w = n (-z⁻¹) * !![z⁻¹,0;0,z] * w * n (-z⁻¹) := by
  simp [hz]

theorem high_input (A k : ℕ) (h : A/2 < k) :
    -((A / 2 : ℕ) : ℤ) ≤ (k : ℤ) - A := by omega

theorem middle_input (H : ℕ) :
    (H : ℤ) - 2*H = -H := by omega

theorem floor_depth (t : ℕ) : (t+2)/2 = t/2+1 := by omega

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    (W W' : V →ₗ[ℂ] V) {c : ℂ}

theorem compare_input (hc : c ≠ 0) (N B D : V →ₗ[ℂ] V) (f : V)
    (e : W (N (W f)) = B (W (D f))) (e' : W' (N (W' f)) = B (W' (D f)))
    (h : W f = c • W' f) (hd : W (D f) = c • W' (D f)) :
    W (N (W' f)) = W' (N (W' f)) := by
  rw [h, hd, map_smul, map_smul, map_smul, ← e'] at e
  exact (smul_right_inj hc).mp e

theorem scalar_one {x : V} (hx : W' x ≠ 0)
    (h : W x = c • W' x) (e : W x = W' x) : c = 1 :=
  smul_left_injective ℂ hx (h.symm.trans (e.trans (one_smul _ _).symm))

theorem scalar_square {f : V} (h : W f = c • W' f)
    (h' : W (W' f) = c • W' (W' f)) (he : W (W f) = W' (W' f))
    (hne : W' (W' f) ≠ 0) : c^2 = 1 := by
  rw [h, map_smul, h', smul_smul, ← sq] at he
  exact smul_left_injective ℂ hne (he.trans (one_smul _ _).symm)

theorem sign_cases (hc : c^2 = 1) : c = 1 ∨ c = -1 :=
  sq_eq_one_iff.mp hc

variable {R : Type*} [CommRing R] [Fintype R]

theorem high_shell (hc : c ≠ 0) (χ : MulChar R ℂ) (ψ : AddChar R ℂ)
    (hχ : detects χ) (hψ : ψ.IsPrimitive)
    (N B D : Rˣ → V →ₗ[ℂ] V) (f : V)
    (e : ∀ z, W (N z (W f)) = B z (W (D z f)))
    (e' : ∀ z, W' (N z (W' f)) = B z (W' (D z f)))
    (h : W f = c • W' f) (hd : ∀ z, W (D z f) = c • W' (D z f))
    (ι : (Rˣ → ℂ) →ₗ[ℂ] V) (ω : Rˣ → ℂ) {a : ℂ} (ha : a ≠ 0)
    (hw : ∀ z : Rˣ, N z (W' f) = a • ι (fun u => ω u * ψ (z.val * u.val))) :
    W (ι (fun u => ω u * χ⁻¹ u.val)) = W' (ι (fun u => ω u * χ⁻¹ u.val)) := by
  let L := (W - W').comp ι
  apply sub_eq_zero.mp
  apply shell_projection χ ψ L ω hχ hψ
  intro z
  have eq := compare_input W W' hc _ _ _ f (e z) (e' z) h (hd z)
  rw [hw, map_smul, map_smul] at eq
  exact sub_eq_zero.mpr ((smul_right_inj ha).mp eq)

end QV.Swan
