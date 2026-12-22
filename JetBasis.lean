import JetField

noncomputable section
namespace QV.Jet

/-! A quadratic p-basis supplies the field-theoretic derivative test.
The coordinates can be arbitrary elements of a field of characteristic two. -/
variable {K : Type*} [Field K] [CharP K 2]

private lemma twice (a : K) : a + a = 0 := by
  have z : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  rw [← two_mul, z, zero_mul]

theorem square_derivative (D : K → K) (prod : ∀ b c, D (b*c) = D b*c+b*D c)
    (t : K) : D (t^2) = 0 := by
  rw [pow_two, prod, mul_comm t, twice]

theorem kernel_of_basis (D : K → K) (add : ∀ b c, D (b+c) = D b + D c)
    (prod : ∀ b c, D (b*c) = D b*c+b*D c) (u : K)
    (hu : D u ≠ 0) (basis : ∀ z, ∃ a b, z = a^2 + u*b^2) (t : K) :
    D t = 0 ↔ ∃ r, t = r^2 := by
  constructor
  · intro h
    obtain ⟨a,b,e⟩ := basis t
    rw [e,add,prod,square_derivative D prod,square_derivative D prod,
        zero_add, mul_zero, add_zero] at h
    have hb : b^2 = 0 := (mul_eq_zero.mp h).resolve_left hu
    exact ⟨a,by rw [e,hb,mul_zero,add_zero]⟩
  · rintro ⟨r,rfl⟩
    exact square_derivative D prod _

theorem differential_product (D : K → K) (add : ∀ b c, D (b+c) = D b + D c)
    (prod : ∀ b c, D (b*c) = D b*c+b*D c) (u : K)
    (hu : D u ≠ 0) (basis : ∀ z, ∃ a b, z = a^2 + u*b^2)
    (b c : K) : b * D c = c * D b ↔ flag b c :=
  zero_derivative_iff_rational_flag D prod (kernel_of_basis D add prod u hu basis) b c

theorem nonsplit_example (D : K → K) (add : ∀ b c, D (b+c) = D b + D c)
    (prod : ∀ b c, D (b*c) = D b*c+b*D c) (u : K)
    (hu : D u ≠ 0) (basis : ∀ z, ∃ a b, z = a^2 + u*b^2) :
    ¬ flag 1 u := by
  rw [flag_iff_square, one_mul, ← kernel_of_basis D add prod u hu basis]
  exact hu

end QV.Jet
