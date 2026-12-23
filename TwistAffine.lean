import TwistHecke

noncomputable section
namespace QV.Twists

open Finset

variable {k V A I : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem simple_involution (S : V →ₗ[k] V) (q : k)
    (h : ∀ v, S (S v) = (q-1) • S v + q • v)
    (hq : q=1) : Function.Involutive S := by
  intro v
  simp [h,hq]

theorem swap_law (S P Q B : V →ₗ[k] V) (q : k)
    (h : ∀ v, P (S v) - S (Q v) = (q-1) • B v)
    (hq : q=1) : ∀ v, P (S v)=S (Q v) := by
  intro v
  apply sub_eq_zero.mp
  simpa [hq] using h v

theorem translate_ratio (u : V) (P Q U : V →ₗ[k] V) (a b : k) (ha : a ≠ 0)
    (hp : P u = a • u) (hq : Q u = b • u)
    (h : ∀ x, U (P x) = Q x) : U u = (b/a) • u := by
  have he := h u
  rw [hp, hq, map_smul] at he
  simpa [smul_smul,ha,div_eq_inv_mul] using congrArg (a⁻¹ • ·) he

/-- Pulling back the transfer from Iwahori level to full level sums the
finite Weyl translates. If translations separate the coordinates then
transfer preserves the nonzero eigenclass, with all away eigenvalues. -/
theorem spherical_trace [Fintype A] [One A] (T : A → V →ₗ[k] V)
    (T1 : ∀ v, T 1 v=v) (U : I → V →ₗ[k] V)
    (π : A → I → I) (hp : Function.Injective π)
    (hu : ∀ w i x, U i (T w x)=T w (U (π w i) x))
    (b : I → k) (hb : Function.Injective b)
    (x : V) (hx : x ≠ 0) (heig : ∀ i, U i x=b i • x)
    {W : Type*} [AddCommGroup W] [Module k W] (pull : W →ₗ[k] V) (push : V →ₗ[k] W)
    (h : ∀ v, pull (push v) = ∑ w, T w v)
    {J : Type*} (R : J → V →ₗ[k] V) (D : J → W →ₗ[k] W) (c : J → k)
    (hr : ∀ j, R j x=c j • x) (hd : ∀ j v, D j (push v) = push (R j v)) :
    push x ≠ 0 ∧ ∀ j, D j (push x) = c j • push x := by
  constructor
  · refine lower_level U b hb π hp 1 (fun w => T w x) (by simpa [T1] using hx)
      ?_ pull (map_zero _) (push x) (h x)
    intro w i
    rw [hu,heig,map_smul]
  · intro j
    rw [hd,hr,map_smul]

end QV.Twists
