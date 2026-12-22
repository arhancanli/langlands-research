import Mathlib.RingTheory.Nakayama

/-! Selecting a generalized summand detected by a character of a faithful
finite module. The one-place relations can be smaller than the kernel. -/
namespace QV.Spectrum

variable {K A M : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module A M]

theorem fiber_proper [Module.Finite A M] [FaithfulSMul A M]
    (y : A →ₐ[K] K) :
    RingHom.ker y • (⊤ : Submodule A M) ≠ ⊤ := by
  intro h
  obtain ⟨r, hr, kill⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (RingHom.ker y) (⊤ : Submodule A M) Module.Finite.fg_top h.ge
  have e : r = 0 := eq_of_smul_eq_smul (α := M) fun x => by
    rw [kill x Submodule.mem_top, zero_smul]
  simp [RingHom.mem_ker, e] at hr

theorem invert_mod_character (y : A →ₐ[K] K) (r : A) (hr : y r ≠ 0)
    (x : M) (hx : r • x ∈ RingHom.ker y • (⊤ : Submodule A M)) :
    x ∈ RingHom.ker y • (⊤ : Submodule A M) := by
  let s := algebraMap K A ((y r)⁻¹)
  have hs : 1 - s * r ∈ RingHom.ker y := by
    rw [RingHom.mem_ker, map_sub, map_one, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply,
      inv_mul_cancel₀ hr, sub_self]
  have h₁ : (1 - s*r) • x ∈ RingHom.ker y • (⊤ : Submodule A M) :=
    Submodule.smul_mem_smul hs Submodule.mem_top
  have h₂ := (RingHom.ker y • (⊤ : Submodule A M)).smul_mem s hx
  simpa only [sub_smul, one_smul, mul_smul, sub_add_cancel] using
    (RingHom.ker y • (⊤ : Submodule A M)).add_mem h₁ h₂

theorem generalized_character (y : A →ₐ[K] K) (x : M)
    (hx : x ∉ RingHom.ker y • (⊤ : Submodule A M))
    (a : A) (b : K) (n : ℕ)
    (h : (a - algebraMap K A b)^n • x ∈ RingHom.ker y • (⊤ : Submodule A M)) :
    y a = b := by
  by_contra hn
  refine hx (invert_mod_character y _ ?_ x h)
  rw [map_pow, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply]
  exact pow_ne_zero n (sub_ne_zero.mpr hn)

/-- One index works for all operators. No choice of a common exponent or
of a common eigenvector in the original module is required. -/
theorem select_character [Module.Finite A M] [FaithfulSMul A M]
    {ι : Type*} (y : A →ₐ[K] K) (χ : ι → A → K)
    (T : Submodule A M) (hT : T ≤ RingHom.ker y • (⊤ : Submodule A M))
    (F : ι → Submodule A M) (hspan : T ⊔ (⨆ i, F i) = ⊤)
    (hχ : ∀ i, ∀ x ∈ F i, ∀ a, ∃ n : ℕ, (a - algebraMap K A (χ i a))^n • x ∈ T) :
    ∃ i, ∀ a, y a = χ i a := by
  have ex : ∃ i, ¬ F i ≤ RingHom.ker y • (⊤ : Submodule A M) := by
    by_contra! h
    apply fiber_proper (M := M) y
    exact top_unique (hspan.ge.trans (sup_le hT (iSup_le h)))
  obtain ⟨i, hi⟩ := ex
  obtain ⟨x, hx, hn⟩ := Set.not_subset.mp hi
  refine ⟨i, fun a => ?_⟩
  obtain ⟨n, h⟩ := hχ i x hx a
  exact generalized_character y x hn a (χ i a) n (hT h)

end QV.Spectrum
