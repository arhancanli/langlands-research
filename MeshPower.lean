import MeshAverage

/-! Evaluation of the diagonal block for every unit frequency in a cyclic
quotient, in the normalization of OrbitFrame. -/
noncomputable section
open Finset AddChar ZMod
namespace QV.Mesh
variable {p E : ℕ} [hp : Fact p.Prime] (H : ℕ)

theorem last_ne : ((p^H : ℕ) : ZMod (p^(H+1))) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.out.pos H)
    (pow_lt_pow_right₀ hp.out.one_lt (Nat.lt_succ_self H))

theorem last_div (z : ZMod (p^(H+1))) (hz : z ≠ 0) :
    z ∣ ((p^H : ℕ) : ZMod (p^(H+1))) := by
  have hn : z.val ≠ 0 := by
    intro he
    apply hz
    rw [← ZMod.natCast_zmod_val z,he,Nat.cast_zero]
  have hle : padicValNat p z.val ≤ H := by
    by_contra! hf
    have hd : p^(H+1) ∣ z.val := (pow_dvd_pow p hf).trans pow_padicValNat_dvd
    apply hz
    rw [← ZMod.natCast_zmod_val z, ZMod.natCast_eq_zero_iff]
    exact hd
  have hu := (unit_part (p := p) H hn).symm.dvd
  rw [ZMod.natCast_zmod_val] at hu
  exact hu.trans (map_dvd (Nat.castRingHom _) (pow_dvd_pow p hle))

theorem shift_ne {k : ZMod (p^(H+1))} (hk : IsUnit k) :
    stdAddChar.mulShift k ((p^H:ℕ) : ZMod (p^(H+1))) ≠ 1 := by
  rw [mulShift_apply, ← (stdAddChar (N:=p^(H+1))).map_zero_eq_one,
    injective_stdAddChar.ne_iff]
  exact fun h => last_ne H (hk.mul_right_eq_zero.mp h)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def block {P : ℕ} [NeZero P] (k : ZMod P) (f : ZMod P → ZMod P)
    (Y : ZMod P → V) (u : (ZMod P)ˣ) :=
  ((P:ℂ)⁻¹ * (P:ℂ)⁻¹) •
    ∑ x, ∑ y, stdAddChar (x*k-y*k) • Y ((f x - f y)*u.val)

theorem avg_block {P : ℕ} [NeZero P] [IsLocalRing (ZMod P)]
    (δ : ZMod P) (hd : δ ≠ 0) (hf : ∀ z : ZMod P, z ≠ 0 → z ∣ δ)
    (k : ZMod P) (he : stdAddChar.mulShift k δ ≠ 1)
    (f : ZMod P → ZMod P) (ha : ∀ x y, Associated (f x - f y) (x-y)) (Y : ZMod P → V) :
    ∑ u, block k f Y u = (P : ℂ)⁻¹ • (orbit Y 0 - orbit Y δ) := by
  have h1 (u : (ZMod P)ˣ) : block k f Y u =
      ((P:ℂ)⁻¹ * (P:ℂ)⁻¹) • plane (stdAddChar.mulShift k) f Y u := by
    unfold block plane
    rw [sum_comm]
    simp only [mulShift_apply]
    congr 1
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    congr 2
    ring
  simp only [h1, ← smul_sum, average hd hf _ he _ ha, ZMod.card]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,mul_assoc,
    inv_mul_cancel₀ (NeZero.ne (P:ℂ)),mul_one]

theorem avg_power (ho : Odd p) (hE : 1 < E) (hd : p ∣ E-1) (hu : ¬p ∣ E)
    {k : ZMod (p^(H+1))} (hk : IsUnit k) (Y : ZMod (p^(H+1)) → V) :
    ∑ u, block k (fun i => ↑(geom E i.val)) Y u =
      ((p^(H+1) : ℕ) : ℂ)⁻¹ •
        (orbit Y 0 - orbit Y ((p^H:ℕ) : ZMod (p^(H+1)))) :=
  avg_block _ (last_ne H) (last_div H) k (shift_ne H hk) _ (geom_pairs H ho hE hd hu) Y

end QV.Mesh
