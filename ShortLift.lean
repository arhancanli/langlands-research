import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic

noncomputable section
namespace QV.Short

/- An incoming matrix block starts one order later than the normal
block. The leading equations force every kernel vector to be
divisible by the parameter. The second step iterates this test. -/
variable {R X Y : Type*} [CommRing R] [AddCommGroup X] [AddCommGroup Y]
  [Module R X] [Module R Y]

def separated (p : R) (M : Type*) [AddCommGroup M] [Module R M] :=
  ∀ x : M, (∀ i : ℕ, ∃ y : M, x = (p ^ i) • y) → x = 0

theorem descend_kernel {p : R} (F : X →ₗ[R] Y)
    (reg : ∀ y : Y, p • y = 0 → y = 0)
    (first : ∀ x, F x = 0 → ∃ z, x = p • z) (x : X) (h : F x = 0) (i : ℕ) :
    ∃ z : X, x = (p ^ i) • z ∧ F z = 0 := by
  induction i with
  | zero => exact ⟨x,by rw [pow_zero,one_smul],h⟩
  | succ i ih =>
    obtain ⟨y,hy,hfy⟩ := ih
    obtain ⟨z,hz⟩ := first y hfy
    rw [hz,map_smul] at hfy
    exact ⟨z,by rw [pow_succ,mul_smul,hy,hz], reg _ hfy⟩

theorem generic_injection {p : R} (F : X →ₗ[R] Y)
    (reg : ∀ y : Y, p • y = 0 → y = 0) (sep : separated p X)
    (first : ∀ x, F x = 0 → ∃ z, x = p • z) : Function.Injective F := by
  intro x y he
  apply sub_eq_zero.mp
  apply sep
  intro i
  have h : F (x-y) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨v,hv,_⟩ := descend_kernel F reg first _ h i
  exact ⟨v,hv⟩

theorem normal_then_block {k M N B C : Type*} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    (m : X → M) (n : X → N) (L : M →ₗ[k] B) (U : N →ₗ[k] B) (D : N →ₗ[k] C)
    (hL : Function.Injective L) (hD : Function.Injective D)
    {p : R} (F : X →ₗ[R] Y)
    (reg : ∀ y : Y, p • y = 0 → y = 0) (sep : separated p X)
    (red : ∀ x, m x = 0 → n x = 0 → ∃ z, x = p • z)
    (orderZero : ∀ x, F x = 0 → D (n x) = 0)
    (orderOne : ∀ x, F x = 0 → L (m x) + U (n x) = 0) :
    Function.Injective F := by
  apply generic_injection F reg sep
  intro x hx
  have hn : n x = 0 := hD ((orderZero x hx).trans (map_zero D).symm)
  have hb := orderOne x hx
  rw [hn,map_zero,add_zero] at hb
  exact red x (hL (hb.trans (map_zero L).symm)) hn

theorem annihilator_projection {k M N : Type*} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (P : M →ₗ[k] N) (B : M →ₗ[k] M →ₗ[k] k)
    (h : ∀ x, P x = 0 → ∀ y, B x y = 0)
    {s t : M} (h1 : P s = P t) (u : M) : B s u = B t u := by
  have he := h (s - t) (by rw [map_sub,h1,sub_self]) u
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at he
  exact he

end QV.Short
