import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Module.Submodule.Ker

/-! Testing a one-dimensional top quotient by a leading coefficient.
All orders here are Laurent coefficients in one fixed transverse family. -/
namespace QV.Occurs
variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

theorem no_lift_of_leading_term (lower : Submodule k M) (x : M)
    (htop : x ∉ lower → ∀ y : M, ∃ t : k, y - t • x ∈ lower)
    (L : M →ₗ[k] k) (hL : ∃ y, L y ≠ 0) (h0 : ∀ y ∈ lower, L y = 0)
    (hx : L x = 0) : x ∈ lower := by
  obtain ⟨y,hy⟩ := hL
  by_contra hx'
  obtain ⟨t,ht⟩ := htop hx' y
  apply hy
  simpa [hx] using h0 _ ht

theorem leading_term_excludes_cusp (lower cusp : Submodule k M)
    (h : ∀ x ∈ cusp, x ∉ lower → ∀ y : M, ∃ t : k, y - t • x ∈ lower)
    (hfree : ∀ x ∈ cusp, x ∈ lower → x = 0)
    (L : M →ₗ[k] k) (hL : ∃ y, L y ≠ 0) (h0 : ∀ y ∈ lower, L y = 0)
    (hc : ∀ x ∈ cusp, L x = 0) : cusp = ⊥ := by
  refine eq_bot_iff.mpr (fun x hx => ?_)
  exact hfree x hx (no_lift_of_leading_term lower x (h x hx) L hL h0 (hc x hx))

/-- In a family with poles of order at most d, the coefficient of order 1-d
of hE is h'(0) times the coefficient of order -d of E if h(0)=0. -/
theorem improve_order (h₁ : k) (L J : M →ₗ[k] k) (h : M → M)
    (hu : h₁ ≠ 0) (he : ∀ x, J (h x) = h₁ * L x)
    (x : M) (hz : J (h x) = 0) : L x = 0 := by
  exact (mul_eq_zero.mp ((he x).symm.trans hz)).resolve_left hu

theorem leading_term_on_sum (L : M →ₗ[k] k) (A B : Submodule k M)
    (hA : ∀ x ∈ A, L x = 0) (hB : ∀ x ∈ B, L x = 0) :
    ∀ x ∈ A ⊔ B, L x = 0 := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,hA a ha,hB b hb,add_zero]

theorem double_pole_excludes_cusp (A B cusp : Submodule k M)
    (h : ∀ x ∈ cusp, x ∉ A ⊔ B → ∀ y : M, ∃ t : k, y - t • x ∈ A ⊔ B)
    (hfree : ∀ x ∈ cusp, x ∈ A ⊔ B → x = 0)
    (L J : M →ₗ[k] k) (hL : ∃ y, L y ≠ 0) (hc : ∀ x ∈ cusp, L x = 0)
    (a b : k) (ha : a ≠ 0) (hb : b ≠ 0) (f g : M → M)
    (hf : ∀ x, J (f x) = a * L x) (hg : ∀ x, J (g x) = b * L x)
    (hA : ∀ x ∈ A, J (f x) = 0) (hB : ∀ x ∈ B, J (g x) = 0) :
    cusp = ⊥ := by
  refine leading_term_excludes_cusp (A ⊔ B) cusp h hfree L hL ?_ hc
  exact leading_term_on_sum L A B
    (fun x hx => improve_order a L J f ha hf x (hA x hx))
    (fun x hx => improve_order b L J g hb hg x (hB x hx))

end QV.Occurs
