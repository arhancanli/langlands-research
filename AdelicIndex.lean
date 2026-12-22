import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement

noncomputable section
namespace QV.Adelic

variable {G S T : Type*} [Group G] [Group S] [Group T] {p : ℕ}

def Primary (p : ℕ) {G : Type*} [Group G] (g : G) := ∃ j : ℕ, g ^ p ^ j = 1

/-- No normality assumption on the subgroup of bounded index. -/
theorem primary_mem (U : Subgroup G) (hp : p.Prime) (h0 : U.index ≠ 0)
    (hi : U.index < p) {x : G} (hx : Primary p x) : x ∈ U := by
  obtain ⟨j,hj⟩ := hx
  obtain ⟨m,hm,hle,he⟩ := U.exists_pow_mem_of_index_ne_zero h0 x
  have hc := hp.coprime_iff_not_dvd.mpr
    (show ¬ p ∣ m from fun h => (not_le_of_gt (hle.trans_lt hi)) (Nat.le_of_dvd hm h))
  have hg : m.Coprime (orderOf x) :=
    (hc.symm.pow_right j).of_dvd_right (orderOf_dvd_of_pow_eq_one hj)
  exact (Subgroup.zpowers_le.mpr he) (mem_zpowers_pow_iff.mpr hg)

theorem primary_map (f : S →* G) {x : S} (h : Primary p x) : Primary p (f x) := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j, by rw [← map_pow, hj, map_one]⟩

theorem primary_lift (f : S →* T) (hk : ∀ x : S, f x = 1 → Primary p x)
    {x : S} (h : Primary p (f x)) : Primary p x := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨k,hk⟩ := hk (x ^ p ^ j) (by rw [map_pow, hj])
  exact ⟨j+k,by rw [pow_add, pow_mul, hk]⟩

/-- Work on any finite congruence quotient. The kernel has p-power
exponent elementwise. Only the special fibre needs a generation theorem. -/
theorem bounded_index_cover (U : Subgroup G) (hp : p.Prime) (h0 : U.index ≠ 0)
    (hi : U.index < p) (π : S →* G) (f : S →* T) (hs : Function.Surjective f)
    (hk : ∀ x : S, f x = 1 → Primary p x)
    (hgen : Subgroup.closure {x : T | Primary p x} = ⊤) :
    ∀ x, π x ∈ U := by
  let W := U.comap π
  have inc : ∀ x, Primary p (f x) → x ∈ W :=
    fun _ h => primary_mem U hp h0 hi (primary_map π (primary_lift f hk h))
  have ht : ⊤ ≤ W.map f := by
    rw [← hgen, Subgroup.closure_le]
    intro t ht
    obtain ⟨x,rfl⟩ := hs t
    exact ⟨x, inc x ht, rfl⟩
  intro x
  obtain ⟨y,hy,hxy⟩ := ht (show f x ∈ (⊤ : Subgroup T) from trivial)
  have he : (y⁻¹ * x) ∈ W :=
    inc _ ⟨0,by rw [map_mul, map_inv, hxy, inv_mul_cancel, one_pow]⟩
  change x ∈ W
  simpa only [mul_inv_cancel_left] using W.mul_mem hy he

end QV.Adelic
