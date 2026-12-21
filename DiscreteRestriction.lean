import DiscreteCosets

/-! Restriction to a smaller flag group. The numerical issue is that several
large chambers can restrict to a single smaller chamber. Sum their coefficients
with the moving Euler factors *before* applying the smaller Reynolds operator. -/

namespace QV.Discrete

open Finset

variable {G K I J : Type*} [Group G] [Fintype G] [Field K]
  [MulSemiringAction G K] [Fintype I] [Fintype J] [DecidableEq J]

variable (H : Subgroup G) [Fintype H] [Fintype (G ⧸ H)]

def packet (E p : I → K) (g : G) : K := ∑ i, g • (E i * p i)

noncomputable def piece (E p : I → K) (e : J → K)
    (d : (G ⧸ H) × I → J) (x : (G ⧸ H) × I) : K :=
  (rep H x.1 • E x.2) / e (d x) * (rep H x.1 • p x.2)

noncomputable def restrictPacket (E p : I → K) (e : J → K)
    (d : (G ⧸ H) × I → J) (j : J) : K :=
  ∑ x with d x = j, piece H E p e d x

omit [Fintype G] [Fintype I] [Fintype J] [DecidableEq J] [Fintype H] [Fintype (G ⧸ H)] in
theorem multiply_piece (E p : I → K) (e : J → K)
    (d : (G ⧸ H) × I → J) (he : ∀ j, e j ≠ 0) (x : (G ⧸ H) × I) :
    e (d x) * piece H E p e d x = rep H x.1 • (E x.2 * p x.2) := by
  unfold piece
  rw [← mul_assoc,mul_div_cancel₀ _ (he _),MulSemiringAction.smul_mul]

omit [Fintype G] [Fintype H] in
theorem smaller_sum (E p : I → K) (e : J → K)
    (d : (G ⧸ H) × I → J) (he : ∀ j, e j ≠ 0) :
    ∑ j, e j * restrictPacket H E p e d j =
      ∑ q : G ⧸ H, packet E p (rep H q) := by
  unfold restrictPacket
  conv_rhs =>
    unfold packet
    rw [← Fintype.sum_prod_type']
    enter [2,x]
    rw [← multiply_piece H E p e d he x]
  rw [← Finset.sum_fiberwise Finset.univ d (fun x => e (d x) * piece H E p e d x)]
  refine sum_congr rfl ?_
  intro j _
  rw [mul_sum]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem restriction_identity (E p : I → K) (e : J → K)
    (d : (G ⧸ H) × I → J) (he : ∀ j, e j ≠ 0) :
    ∑ h : H, packet e (restrictPacket H E p e d) h.val =
      ∑ g : G, packet E p g := by
  rw [← coset_sum H (packet E p)]
  refine sum_congr rfl fun h _ => ?_
  unfold packet
  rw [← smul_sum, smaller_sum H E p e d he, smul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [packet, smul_sum, mul_smul]

end QV.Discrete
