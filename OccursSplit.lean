import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! An ideal multiplier and the unramified extension problem.
The base can have dimension greater than one. -/
namespace QV.Occurs
variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] {I : Ideal R}

theorem scalar_of_cross_products (hI : I ≠ ⊥) (b : I → I)
    (h : ∀ a d : I, (b a : R) * d = (b d : R) * a) :
    ∃ c : R, ∀ a : I, (b a : R) = c * a := by
  obtain ⟨a,ha,ha0⟩ := (Submodule.ne_bot_iff I).mp hI
  let u : I := ⟨a,ha⟩
  let K := FractionRing R
  let j := algebraMap R K
  let z : K := j (b u) / j a
  have hja : j a ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr ha0
  have he (d : I) : z * j d = j (b d) := by
    dsimp only [z]
    rw [div_mul_eq_mul_div, div_eq_iff hja, ← map_mul, ← map_mul, h u d]
  let N := Submodule.map (Algebra.linearMap R K) I
  have hn : N ≠ ⊥ := (Submodule.ne_bot_iff N).mpr ⟨j a, ⟨a,ha,rfl⟩, hja⟩
  have hfg : N.FG := Submodule.FG.map _ (IsNoetherian.noetherian I)
  have hz : ∀ x ∈ N, z * x ∈ N := by
    rintro x ⟨d,hd,rfl⟩
    exact ⟨_, (b ⟨d,hd⟩).property, (he ⟨d,hd⟩).symm⟩
  obtain ⟨c,hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (isIntegral_of_smul_mem_submodule N hn hfg z hz)
  refine ⟨c, fun d => IsFractionRing.injective R K ?_⟩
  rw [map_mul, hc]
  exact (he d).symm

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem lift_annihilated (hI : I ≠ ⊥) (p : R →ₗ[R] M) (hp : Function.Injective p)
    (u : M) (h : ∀ a : I, ∃ b : I, a.val • u = p b.val) :
    ∃ c : R, ∀ a ∈ I, a • (u - p c) = 0 := by
  choose b hb using h
  have hcross (a d : I) : (b a : R) * d = (b d : R) * a := by
    apply hp
    rw [mul_comm, mul_comm _ (a : R), ← smul_eq_mul, ← smul_eq_mul (a : R),
      map_smul, map_smul, ← hb, ← hb, smul_comm]
  obtain ⟨c,hc⟩ := scalar_of_cross_products hI b hcross
  refine ⟨c, fun a ha => ?_⟩
  rw [smul_sub, sub_eq_zero, hb ⟨a,ha⟩, hc, mul_comm, ← smul_eq_mul, map_smul]


/-- A specialization functional that takes the value 1 on the generator of
the free part forces a lift of the residual eigenvector. -/
theorem regular_value_lifts (hI : I ≠ ⊥) (p : R →ₗ[R] M) (hp : Function.Injective p)
    (q E : M →ₗ[R] R ⧸ I) (hqp : ∀ r, q (p r) = 0)
    (hex : ∀ x, q x = 0 → ∃ r, x = p r) (hE : ∀ r, E (p r) = Ideal.Quotient.mk I r)
    (u : M) : ∃ v : M, q v = q u ∧ ∀ a ∈ I, a • v = 0 := by
  have h (a : I) : ∃ b : I, a.val • u = p b.val := by
    have hz (x : R ⧸ I) : a.val • x = 0 := by
      change Ideal.Quotient.mk I a.val * x = _
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr a.property, zero_mul]
    obtain ⟨b,hb⟩ := hex (a.val • u) (by rw [map_smul, hz])
    have hbi : b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [← hE, ← hb, map_smul, hz])
    exact ⟨⟨b,hbi⟩,hb⟩
  obtain ⟨c,hc⟩ := lift_annihilated hI p hp u h
  exact ⟨u - p c, by rw [map_sub, hqp, sub_zero], hc⟩

omit [IsNoetherianRing R] [IsIntegrallyClosed R] in
theorem free_part_no_socle (hI : I ≠ ⊥) (p : R →ₗ[R] M) (hp : Function.Injective p)
    {x : M} (hx : ∀ a ∈ I, a • x = 0) (r : R) (h : x = p r) : x = 0 := by
  obtain ⟨a,ha,h0⟩ := (Submodule.ne_bot_iff I).mp hI
  have h1 := hx a ha
  rw [h, ← map_smul, smul_eq_mul] at h1
  have he : a * r = 0 := hp (by rw [h1,map_zero])
  rw [h, (mul_eq_zero.mp he).resolve_left h0, map_zero]


omit [IsNoetherianRing R] [IsIntegrallyClosed R] in
theorem lifts_are_unique (hI : I ≠ ⊥) (p : R →ₗ[R] M) (hp : Function.Injective p)
    (q : M →ₗ[R] R ⧸ I) (hex : ∀ x, q x = 0 → ∃ r, x = p r)
    {u v : M} (hu : ∀ a ∈ I, a • u = 0) (hv : ∀ a ∈ I, a • v = 0)
    (h : q u = q v) : u = v := by
  obtain ⟨r,hr⟩ := hex (u-v) (by rw [map_sub,h,sub_self])
  apply sub_eq_zero.mp
  exact free_part_no_socle hI p hp (fun a ha => by rw [smul_sub, hu a ha, hv a ha, sub_self]) r hr

end QV.Occurs
