import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

/-! One-prime enlargements for the Fourier coefficient argument, with no
nonvanishing hypothesis on the spherical weights. -/
noncomputable section
namespace QV.Sparse

variable {α ι Y : Type*} [DecidableEq ι]

/-- The law on the small space follows from restriction to the large one,
scaling there, and restriction back at an index prime to the new prime. -/
theorem one_prime (b c : α) (y z : Y) (C D : α → Y → ℂ) (w : α → ℂ)
    (hres : ∀ x t, C x t = w x * D x t) (hscale : D b y = D c z)
    (hc : w c = 1) : C b y = w b * C c z := by
  rw [hres b y, hscale, hres c z, hc, one_mul]

/-- Recover all scalar coefficients from those at unit indices. The support
is finite for each index but there is no common bound on its cardinality. -/
theorem all_indices (supp : α → Finset ι) (w : ι → α → ℂ)
    (C : α → Y → ℂ) (D : ι → α → Y → ℂ) (scale : α → Y → Y) (F : Y → ℂ)
    (hres : ∀ i x t, C x t = w i x * D i x t)
    (hunit : ∀ b, supp b = ∅ → ∀ y, C b y = F (scale b y))
    (hstep : ∀ b i, i ∈ supp b → ∀ y, ∃ c z,
       supp c = (supp b).erase i ∧ w i c = 1 ∧
       (∀ j ∈ supp c, w j c = w j b) ∧
       D i b y = D i c z ∧ scale c z = scale b y)
    (b : α) (y : Y) :
    C b y = (∏ i ∈ supp b, w i b) * F (scale b y) := by
  suffices ∀ n : ℕ, ∀ a, (supp a).card ≤ n → ∀ t,
      C a t = (∏ i ∈ supp a, w i a) * F (scale a t) from this _ b le_rfl y
  intro n
  induction n with
  | zero =>
    intro a ha t
    have he : supp a = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ha)
    rw [hunit a he t, he, Finset.prod_empty, one_mul]
  | succ n ih =>
    intro a ha t
    rcases (supp a).eq_empty_or_nonempty with he|⟨i, hi⟩
    · rw [hunit a he t, he, Finset.prod_empty, one_mul]
    obtain ⟨c,z,hs,hw,hothers,hd,hsc⟩ := hstep a i hi t
    have hc : (supp c).card ≤ n := by
      rw [hs, Finset.card_erase_of_mem hi]
      omega
    have hp : (∏ j ∈ supp c, w j c) = ∏ j ∈ supp c, w j a :=
      Finset.prod_congr rfl hothers
    rw [one_prime a c t z C (D i) (w i) (hres i) hd hw, ih c hc z, hp, hsc, hs,
        ← mul_assoc, Finset.mul_prod_erase _ (fun j => w j a) hi]

/-- A Bruhat-coordinate reduction of the last adelic step. The ambient group
contains a rational subgroup, a triangular subgroup and an outside compact
subgroup (including unrestricted arguments at all the retained places). -/
theorem adelic_reduction {G Z : Type*} [Group G] (B Γ K : Subgroup G) (f : G → Z)
    (hB : B ≤ Γ) (htri : ∀ b ∈ B, ∀ x, f (b*x) = f x)
    (hcover : ∀ x : G, ∃ b ∈ B, b*x ∈ K)
    (hsmall : ∀ u ∈ Γ, u ∈ K → ∀ x ∈ K, f (u*x) = f x)
    (g : G) (hg : g ∈ Γ) (x : G) : f (g*x) = f x := by
  obtain ⟨a,ha,hax⟩ := hcover x
  obtain ⟨b,hb,hbx⟩ := hcover (g*x)
  have hu : b*g*a⁻¹ ∈ Γ := Γ.mul_mem (Γ.mul_mem (hB hb) hg) (Γ.inv_mem (hB ha))
  have he : b*g*a⁻¹ = b*(g*x)*(a*x)⁻¹ := by group
  have hk : b*g*a⁻¹ ∈ K := he.symm ▸ K.mul_mem hbx (K.inv_mem hax)
  have e := hsmall _ hu hk _ hax
  rw [show b*g*a⁻¹*(a*x) = b*(g*x) by group, htri b hb, htri a ha] at e
  exact e

end QV.Sparse
