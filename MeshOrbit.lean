import MeshPower

/-! A fixed list of unit classes suffices at every depth.  Multiplication by
E translates both indices and cancels on a diagonal block. -/
noncomputable section
open Finset AddChar ZMod
namespace QV.Mesh
variable {P E p : ℕ} [NeZero P]

def coord (E : ℕ) (x : ZMod P) : ZMod P := geom E x.val

omit [NeZero P] in
theorem geom_period (hd : P ∣ geom E P) (n : ℕ) :
    (geom E (n+P) : ZMod P) = ↑(geom E n) := by
  rw [geom_diff, Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hd,
    mul_zero, add_zero]

omit [NeZero P] in
theorem coord_nat (hd : P ∣ geom E P) (n : ℕ) :
    coord E (n : ZMod P) = (geom E n : ZMod P) := by
  have hp : Function.Periodic (fun i : ℕ => (geom E i : ZMod P)) P := geom_period hd
  unfold coord
  rw [ZMod.val_natCast]
  have hm := hp.nsmul (n / P) (n % P)
  rw [smul_eq_mul, Nat.mul_comm (n/P), Nat.mod_add_div] at hm
  exact hm.symm

theorem coord_add (hd : P ∣ geom E P) (n : ℕ) (x : ZMod P) :
    coord E (x+(n:ZMod P)) = ↑(geom E n) + (E:ZMod P)^n * coord E x := by
  have hx : x + (n:ZMod P) = ((n+x.val : ℕ) : ZMod P) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, add_comm]
  rw [hx,coord_nat hd,geom_diff,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  rfl

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem block_move (hd : P ∣ geom E P) (k : ZMod P) (Y : ZMod P → V)
    {u v : (ZMod P)ˣ} (n : ℕ) (he : v.val = (E:ZMod P)^n * u.val) :
    block k (coord E) Y v = block k (coord E) Y u := by
  unfold block
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight (n:ZMod P)) _ _ fun x => ?_
  refine Fintype.sum_equiv (Equiv.addRight (n:ZMod P)) _ _ fun y => ?_
  change _ = stdAddChar ((x+(n:ZMod P))*k-(y+(n:ZMod P))*k) • Y
    ((coord E (x+(n:ZMod P))-coord E (y+(n:ZMod P)))*u.val)
  rw [he,coord_add hd,coord_add hd]
  congr 2 <;> ring

variable [hp : Fact p.Prime] (H : ℕ)
theorem geom_full (ho : Odd p) (hE : 1 < E) (hd : p ∣ E-1) (hu : ¬p ∣ E) :
    (p^(H+1)) ∣ geom E (p^(H+1)) := by
  have ht := pow_padicValNat_dvd (p:=p) (n:=geom E (p^(H+1)))
  rw [geom_val ho hE hd hu (pow_ne_zero _ hp.out.ne_zero),
    padicValNat.pow, padicValNat.self hp.out.one_lt, mul_one] at ht
  exact ht

theorem coord_bij (ho : Odd p) (hE : 1 < E) (hd : p ∣ E-1) (hu : ¬p ∣ E) :
    Function.Bijective (coord E : ZMod (p^(H+1)) → ZMod (p^(H+1))) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  have ht : Associated (coord E x - coord E y) (x-y) := geom_pairs H ho hE hd hu x y
  rw [h, sub_self] at ht
  obtain ⟨a,ha⟩ := ht
  exact sub_eq_zero.mp (ha.symm.trans (zero_mul _))

theorem power_lift (ho : Odd p) (hE : 1 < E) (hd : p ∣ E-1) (hu : ¬p ∣ E)
    (t : ZMod (p^(H+1))) :
    ∃ n : ℕ, (E:ZMod (p^(H+1)))^n = 1 + t * (↑(E-1) : ZMod (p^(H+1))) := by
  obtain ⟨x,hx⟩ := (coord_bij H ho hE hd hu).surjective t
  refine ⟨x.val,?_⟩
  rw [← hx, coord, ← Nat.cast_mul,geom_eq hE,Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),
    Nat.cast_one,Nat.cast_pow]
  ring

theorem block_congr (ho : Odd p) (hE : 1 < E) (hd : p ∣ E-1) (hu : ¬p ∣ E)
    (k : ZMod (p^(H+1))) (Y : ZMod (p^(H+1)) → V)
    {u v : (ZMod (p^(H+1)))ˣ} (h : (↑(E-1) : ZMod (p^(H+1))) ∣ v.val - u.val) :
    block k (coord E) Y v = block k (coord E) Y u := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨n,hn⟩ := power_lift H ho hE hd hu (t * (↑u⁻¹))
  apply block_move (geom_full H ho hE hd hu) k Y n
  rw [hn, add_mul, one_mul, mul_right_comm (t * _) _ u.val,
    mul_assoc t, u.inv_mul, mul_one, mul_comm, ← ht]
  abel

end QV.Mesh
