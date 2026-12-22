import TACartan
import TAOrbit
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement

/-! From the character comparison at a principal level to finite overlap.
We need a finite quotient only after imposing the level. -/
noncomputable section
open Set Polynomial
namespace QV.TypeA

variable {D E L : Type*} [CommGroup D] [Group E] [Fintype E]
    (χ : L → D →* ℂ) {q : D →* E}

omit [Fintype E] in
theorem character_from_section {s : E → D} (hs : Function.RightInverse s q)
    {l : L} (hl : ∀ d, q d = 1 → χ l d = 1) (d : D) :
    χ l (s (q d)) = χ l d := by
  have h := hl (s (q d) * d⁻¹) (by rw [map_mul,hs,map_inv,mul_inv_cancel])
  calc χ l (s (q d)) = χ l (s (q d) * d⁻¹ * d) := by rw [inv_mul_cancel_right]
    _ = χ l d := by rw [map_mul,h,one_mul]

theorem finite_level_chars (hc : Function.Injective χ) (hq : Function.Surjective q) :
    {l : L | ∀ d, q d = 1 → χ l d = 1}.Finite := by
  classical
  let A := {l : L | ∀ d, q d = 1 → χ l d = 1}
  obtain ⟨s,hs⟩ := hq.hasRightInverse
  let R := nthRootsFinset (Fintype.card E) (1 : ℂ)
  have hm (l : A) (e : E) : χ l.1 (s e) ∈ R := by
    apply (mem_nthRootsFinset Fintype.card_pos (1 : ℂ)).mpr
    rw [← map_pow]
    apply l.2
    rw [map_pow,pow_card_eq_one]
  let f : A → E → R := fun l e => ⟨_,hm l e⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro l k he
  refine Subtype.ext (hc (MonoidHom.ext fun d => ?_))
  have h := congrArg (fun v : E → R => (v (q d)).1) he
  change χ l.1 (s (q d)) = χ k.1 (s (q d)) at h
  rwa [character_from_section χ hs l.2,character_from_section χ hs k.2] at h

variable {G X : Type*} [Group G] [Group L] [MulAction L X]

theorem finite_overlap_from_cartan (hc : Function.Injective χ)
    (hq : Function.Surjective q) {p : G →* D} {K : Subgroup G}
    (hC : cartan p K) (r : X → ℕ) (n : ℕ)
    (hker : ∀ l : L, (∀ u ∈ K.map p, χ l u = 1) → ∀ d, q d = 1 → χ l d = 1)
    (hcoeff : ∀ l : L, ∀ x : X, r x ≤ n → r (l • x) ≤ n →
       ∃ f : G → ℂ, (∃ g, f g ≠ 0) ∧
       (∀ k ∈ K, ∀ g, f (k*g) = χ l (p k) * f g) ∧
       (∀ k ∈ K, ∀ g, f (g*k) = f g)) :
    (overlap r L n).Finite := by
  apply (finite_level_chars χ hc hq).subset
  rintro l ⟨x,hx,hx'⟩
  obtain ⟨f,hf,hl,hr⟩ := hcoeff l x hx hx'
  apply hker
  intro u hu
  exact cartan_character (ψ := 1) hC hl (by simpa using hr) hf hu

end QV.TypeA
