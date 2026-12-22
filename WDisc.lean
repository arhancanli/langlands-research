import WRadii
import WResidue

noncomputable section
namespace QV.Wild

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {k L : Type*} [Field k] [Field L] [Algebra k L] [Fintype k] [Fintype L]

omit [IsUltrametricDist K] [Fintype L] in
theorem residue_unit (O : Subring K) (hO : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1)
    (r : O →+* L) (u : O) (hu : ‖(u : K)‖ = 1) : r u ≠ 0 := by
  have hn : (u : K) ≠ 0 := norm_ne_zero_iff.mp (by rw [hu];exact one_ne_zero)
  let v : O := ⟨(u : K)⁻¹, (hO _).mpr (by rw [norm_inv,hu,inv_one])⟩
  have huv : u*v = 1 := Subtype.ext (show (u : K)*(u : K)⁻¹=1 from mul_inv_cancel₀ hn)
  intro h
  have he := congrArg r huv
  rw [map_mul,map_one,h,zero_mul] at he
  exact zero_ne_one he

theorem disc_degree (p : ℕ) [CharP L p] (O : Subring K)
    (hO : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1) (r : O →+* L) {x a b : K} (ha : a ≠ 0)
    {N d : ℕ} (hN : 0 < N) (hd : N+1 = Fintype.card k ^ d)
    (hx : move a N x = b) (hb : ‖b‖ = ‖a‖^(N+1))
    (hr : ∀ u : O, (u : K) = b/a^(N+1) → ∃ c : k, algebraMap k L c = r u) :
    p ∣ Module.finrank k L := by
  have hu := unit_fibre hN ha (x := x) (by rw [hx, hb])
  rw [hx] at hu
  let z : O := ⟨x/a,(hO _).mpr hu.1.le⟩
  let u : O := ⟨b/a^(N+1),(hO _).mpr hu.2.le⟩
  obtain ⟨c,hc⟩ := hr u rfl
  have hc0 : c ≠ 0 := (map_ne_zero (algebraMap k L)).mp (hc.symm ▸ residue_unit O hO r u hu.2)
  have hz : z^(N+1)-z=u := by
    apply O.subtype_injective
    rw [map_sub,map_pow]
    exact solve_scaled N ha hx
  apply orbit_degree p (x := r z) hc0 d
  rw [hc, ← hd]
  exact reduction_of_solution r hz

theorem killed_character {U : Type*} [AddCommGroup U] {p f : ℕ}
    (h : p ∣ f) {z : U} (hz : p • z = 0) : f • z = 0 := by
  obtain ⟨m,rfl⟩ := h
  rw [Nat.mul_comm,mul_smul,hz,smul_zero]

theorem unramified_residue_zero {U : Type*} [AddCommGroup U] (p : ℕ) [CharP L p]
    {x : L} {c : k} (hc : c ≠ 0) (d : ℕ)
    (h : x^(Fintype.card k^d)-x=algebraMap k L c)
    (e : ℕ) {z : U} (hz : p • z = 0) : e • Module.finrank k L • z = 0 := by
  rw [killed_character (orbit_degree p hc d h) hz,smul_zero]

end QV.Wild
