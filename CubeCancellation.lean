import CubeLocal

/-! Correlation estimate at prime powers, including all powers ≥ 2. -/
noncomputable section
open scoped Classical
namespace QV.Cube
variable {A : Type*} [CommRing A] [IsDedekindDomain A] [Infinite A]
    (P : Ideal A) [P.IsMaximal] (r : ℕ)
    [Fintype (A ⧸ P^r)] [Fintype (MulChar (A ⧸ P^r) ℂ)]
    {ψ : AddChar (A ⧸ P^r) ℂ}

omit [Infinite A] in
theorem prime_power_sup (hr : 2 ≤ r) (hP : P ≠ 0)
    (hp : ψ.IsPrimitive) (h2 : IsUnit (2 : A ⧸ P^r))
    (h3 : IsUnit (3 : A ⧸ P^r)) (z : (A ⧸ P^r)ˣ) : ‖primitiveKernel ψ z‖ ≤ 3 := by
  obtain ⟨k,hk,f,hf⟩ := lift_units (P:=P) hr
  let _ := hk
  obtain ⟨κ,hκ,hK⟩ := (ideal_power P r hr hP hp h2 h3).1
  rw [hK,norm_mul,scalar_norm κ hκ,one_mul]
  exact roots_size hf h3 ψ z

theorem prime_power_bound (hr : 2 ≤ r) (hP : P ≠ 0)
    (hp : ψ.IsPrimitive) (h2 : IsUnit (2 : A ⧸ P^r))
    (h3 : IsUnit (3 : A ⧸ P^r)) (B : (A ⧸ P^r)ˣ) (T : A ⧸ P^r)
    (x : A) (hx : Ideal.Quotient.mk (P^r) x = 1-B.val ∨ Ideal.Quotient.mk (P^r) x = T) :
    ‖corr (primitiveKernel ψ) ψ B T‖ ≤
       6 * (Ideal.absNorm (P^r) : ℝ)^((2:ℝ)/3) *
          (Ideal.absNorm (P^r ⊔ Ideal.span {x}) : ℝ) := by
  obtain ⟨k,hk,f,hf⟩ := lift_units (P:=P) hr
  let _ := hk
  let I := P^(r/2)
  let J := P^(r-r/2)
  let _ : Fintype (part (P^r) I) := Fintype.ofFinite _
  have hu : J*I=P^r := by
    rw [show J=P^(r-r/2) from rfl,show I=P^(r/2) from rfl, ← pow_add,
       Nat.sub_add_cancel (by omega : r/2 ≤ r)]
  have hd := part_dual (show J≠0 from pow_ne_zero _ hP) ((mul_comm I J).trans hu)
  have he := part_dual (show I≠0 from pow_ne_zero _ hP) hu
  have hl : part (P^r) J ≤ part (P^r) I :=
    Ideal.map_mono (show J ≤ I from Ideal.pow_le_pow_right (by omega))
  have hn : Null (part (P^r) J) := fun u hu' v hv => (he u).mpr hu' v (hl hv)
  rw [(ideal_power P r hr hP hp h2 h3).2 B T]
  have hh := cubic_bound hf hp hn hd h2 h3 B T (Ideal.Quotient.mk (P^r) x) hx
  rw [kill_norm hp] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (block_norm (P:=P) hr) (by norm_num)) (by positivity))

theorem prime_power_min (hr : 2 ≤ r) (hP : P ≠ 0)
    (hp : ψ.IsPrimitive) (h2 : IsUnit (2 : A ⧸ P^r))
    (h3 : IsUnit (3 : A ⧸ P^r)) (B : (A ⧸ P^r)ˣ) (T : A ⧸ P^r)
    (a b : A) (ha : Ideal.Quotient.mk (P^r) a = 1-B.val)
    (hb : Ideal.Quotient.mk (P^r) b = T) :
    ‖corr (primitiveKernel ψ) ψ B T‖ ≤
       6 * (Ideal.absNorm (P^r) : ℝ)^((2:ℝ)/3) *
          min (Ideal.absNorm (P^r ⊔ Ideal.span {a}) : ℝ)
              (Ideal.absNorm (P^r ⊔ Ideal.span {b}) : ℝ) := by
  rcases min_choice (Ideal.absNorm (P^r ⊔ Ideal.span {a}) : ℝ)
      (Ideal.absNorm (P^r ⊔ Ideal.span {b}) : ℝ) with h|h
  · rw [h]
    exact prime_power_bound P r hr hP hp h2 h3 B T a (Or.inl ha)
  rw [h]
  exact prime_power_bound P r hr hP hp h2 h3 B T b (Or.inr hb)

end QV.Cube
