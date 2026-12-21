import MatrixTree
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The model specializes to every prime p over the actual field of p-adic numbers. -/
noncomputable section
namespace QV.BT.Qp
variable (p : ℕ) [hp : Fact p.Prime]

def data : Discrete ℚ_[p] where
  ord := Padic.valuation
  mul := fun h k => Padic.valuation_mul h k
  triangle := fun h => Padic.le_valuation_add h
  π := p
  π_ne := by exact_mod_cast hp.out.ne_zero
  uniform := Padic.valuation_p

theorem integral (x : ℚ_[p]) : (data p).B 0 x ↔ ‖x‖ ≤ 1 := by
  rw [Padic.norm_le_one_iff_val_nonneg]
  constructor
  · rintro (rfl | h)
    · simp
    · exact h
  · exact Or.inr

theorem reduction (x : ℤ_[p]) :
    (data p).B 1 (x : ℚ_[p]) ↔ PadicInt.toZMod x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have hn := PadicInt.coe_ne_zero.mpr hx
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
  have span := PadicInt.mem_span_pow_iff_le_valuation x hx 1
  rw [pow_one] at span
  rw [span]
  change ((x : ℚ_[p]) = 0 ∨ 1 ≤ (x : ℚ_[p]).valuation) ↔ _
  rw [PadicInt.valuation_coe, or_iff_right hn]
  exact_mod_cast Iff.rfl

theorem residue_eq (x y : ℤ_[p]) :
    (data p).B 1 ((x : ℚ_[p]) - (y : ℚ_[p])) ↔ PadicInt.toZMod x = PadicInt.toZMod y := by
  rw [← PadicInt.coe_sub, reduction, map_sub, sub_eq_zero]

def digits : (data p).Digits (ZMod p) where
  rep i := (i.val : ℚ_[p])
  zero := by simp
  integral i := by
    rw [integral, ← PadicInt.coe_natCast, PadicInt.norm_coe]
    exact PadicInt.norm_le_one _
  cover x h := by
    let z : ℤ_[p] := ⟨x,(integral p x).mp h⟩
    refine ⟨PadicInt.toZMod z, ?_⟩
    apply (residue_eq p z ((PadicInt.toZMod z).val : ℤ_[p])).mpr
    rw [map_natCast, ZMod.natCast_zmod_val]
  sep i j h := by
    have e := (residue_eq p (i.val : ℤ_[p]) (j.val : ℤ_[p])).mp h
    simpa only [map_natCast, ZMod.natCast_zmod_val] using e

theorem degree (x : (data p).Vertex) :
    ((digits p).geometry.S x 1).card = p+1 := by
  rw [(digits p).geometry.degree, ZMod.card]

abbrev spherical := (digits p).geometry.spherical ℂ

/-- A normalized Satake isomorphism for the operator realization of the spherical
Hecke algebra. The normalization is specified by a choice of square root. -/
def satake (a : ℂ) (ha : a^2 = (p : ℂ)) : spherical p ≃ₐ[ℂ] QV.Dual.fixed ℂ :=
  (digits p).geometry.satake (Fintype.card_pos) a (by rw [ZMod.card,ha])

theorem generator (a : ℂ) (ha : a^2 = (p : ℂ)) :
    (satake p a ha ((digits p).geometry.sphere ℂ 1)).val = QV.Dual.trace a :=
  (digits p).geometry.satake_generator _ _ _

theorem all_operators (T : Module.End ℂ ((data p).Vertex → ℂ)) :
    T ∈ spherical p ↔ QV.Tree.Geometry.FiniteRows T ∧
      ∀ A : G₂ ℚ_[p], ∀ f : (data p).Vertex → ℂ, ∀ x,
        T (fun y => f (A • y)) x = T f (A • x) :=
  (digits p).spherical_iff T

#print axioms QV.BT.Qp.all_operators
#print axioms QV.BT.Qp.generator
end QV.BT.Qp
