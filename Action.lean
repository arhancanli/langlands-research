import Tree

/-! Characterize the spherical algebra by symmetry and finiteness,
without assuming that arbitrary linear maps on a product have matrix rows. -/
noncomputable section
open Module Finset
namespace QV.Tree.Geometry

variable {V K : Type*} [Field K] {q : ℕ} (G : Geometry V q)
variable (H : Set (Equiv.Perm V))

def FiniteRows (A : End K (V → K)) : Prop :=
  ∀ x, ∃ S : Finset V, ∀ f g : V → K, (∀ y ∈ S, f y = g y) → A f x = A g x

def Commutes (A : End K (V → K)) : Prop :=
  ∀ e ∈ H, ∀ f : V → K, ∀ x, A (f ∘ e) x = A f (e x)

def Preserves : Prop := ∀ e ∈ H, ∀ x y, G.d (e x) (e y) = G.d x y

def PairTransitive : Prop :=
  ∀ x y z w, G.d x y = G.d z w → ∃ e ∈ H, e x = z ∧ e y = w

theorem necessary (iso : G.Preserves H) {A : End K (V → K)}
    (ha : A ∈ G.spherical K) : FiniteRows A ∧ Commutes H A := by
  classical
  unfold spherical at ha
  induction ha using Algebra.adjoin_induction with
  | mem A ha =>
    obtain ⟨n,rfl⟩ := ha
    constructor
    · exact fun x => ⟨G.S x n, fun _ _ h => sum_congr rfl h⟩
    · intro e he f x
      rw [T_apply, T_apply]
      apply sum_bij' (fun z _ => e z) (fun z _ => e.symm z)
      · exact fun z hz => (G.mem _ _ _).mpr ((iso e he x z).trans ((G.mem _ _ _).mp hz))
      · intro z hz
        rw [G.mem, ← iso e he, Equiv.apply_symm_apply]
        exact (G.mem _ _ _).mp hz
      · exact fun z _ => e.symm_apply_apply z
      · exact fun z _ => e.apply_symm_apply z
      · exact fun _ _ => rfl
  | algebraMap a =>
    constructor
    · intro x
      refine ⟨{x}, fun f g h => ?_⟩
      change a * f x = a * g x
      rw [h x (mem_singleton_self x)]
    · exact fun _ _ _ _ => rfl
  | add A B _ _ ha hb =>
    constructor
    · intro x
      obtain ⟨s,hs⟩ := ha.1 x
      obtain ⟨t,ht⟩ := hb.1 x
      refine ⟨s ∪ t, fun f g h => ?_⟩
      exact congrArg₂ (· + ·) (hs f g fun y hy => h y (mem_union_left _ hy))
        (ht f g fun y hy => h y (mem_union_right _ hy))
    · exact fun e he f x => congrArg₂ (· + ·) (ha.2 e he f x) (hb.2 e he f x)
  | mul A B _ _ ha hb =>
    constructor
    · intro x
      obtain ⟨s,hs⟩ := ha.1 x
      choose t ht using hb.1
      refine ⟨s.biUnion t, fun f g h => hs (B f) (B g) ?_⟩
      exact fun y hy => ht y f g fun z hz => h z (mem_biUnion.mpr ⟨y,hy,hz⟩)
    · intro e he f x
      change A (B (f ∘ e)) x = A (B f) (e x)
      rw [show B (f ∘ e) = B f ∘ e from funext (hb.2 e he f)]
      exact ha.2 e he (B f) x

section
variable [DecidableEq V]

def point (K : Type*) [Field K] (y : V) : V → K := fun v => if v = y then 1 else 0

theorem point_ext {A B : End K (V → K)} (ha : FiniteRows A) (hb : FiniteRows B)
    (h : ∀ x y, A (point K y) x = B (point K y) x) : A = B := by
  ext f x
  obtain ⟨s,hs⟩ := ha x
  obtain ⟨t,ht⟩ := hb x
  let g := ∑ y ∈ s ∪ t, f y • point K y
  have hg : ∀ z ∈ s ∪ t, f z = g z := by
    intro z hz
    simp [g, Finset.sum_apply, point, hz]
  rw [hs f g (fun z hz => hg z (mem_union_left _ hz)),
    ht f g (fun z hz => hg z (mem_union_right _ hz))]
  simp only [g, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, h]

theorem radial (tr : G.PairTransitive H) {A : End K (V → K)} (ha : Commutes H A)
    (x y z w : V) (h : G.d x y = G.d z w) : A (point K y) x = A (point K w) z := by
  obtain ⟨e,he,rfl,rfl⟩ := tr x y z w h
  rw [← ha e he]
  have hp : point K (e y) ∘ e = point K y := by
    funext v
    simp [point]
  rw [hp]
end

theorem characterization [Nonempty V] (iso : G.Preserves H) (tr : G.PairTransitive H)
    (A : End K (V → K)) :
    A ∈ G.spherical K ↔ FiniteRows A ∧ Commutes H A := by
  classical
  refine ⟨G.necessary H iso, ?_⟩
  rintro ⟨ha,hc⟩
  obtain ⟨o⟩ := ‹Nonempty V›
  obtain ⟨s,hs⟩ := ha o
  let D := s.image (G.d o)
  let c : ℕ → K := fun n => if h : ∃ y, G.d o y = n then A (point K h.choose) o else 0
  let B : End K (V → K) := ∑ n ∈ D, c n • G.T K n
  have hb : B ∈ G.spherical K := by
    apply Subalgebra.sum_mem
    exact fun n _ => (G.spherical K).smul_mem (Algebra.subset_adjoin (Set.mem_range_self n)) _
  suffices A = B by rwa [this]
  apply point_ext ha (G.necessary H iso hb).1
  intro x y
  have eval : B (point K y) x = if G.d x y ∈ D then c (G.d x y) else 0 := by
    change (∑ n ∈ D, c n • G.T K n) (point K y) x = _
    simp [LinearMap.sum_apply, Finset.sum_apply, point, G.mem]
  rw [eval]
  obtain ⟨e, hem, he, _⟩ := tr x x o o (((G.zero x x).mpr rfl).trans ((G.zero o o).mpr rfl).symm)
  have hed : G.d o (e y) = G.d x y := by
    rw [← he]
    exact iso e hem x y
  rw [G.radial H tr hc x y o (e y) hed.symm]
  split
  · have h : ∃ w, G.d o w = G.d x y := ⟨e y, hed⟩
    dsimp only [c]
    rw [dite_eq_left h]
    exact G.radial H tr hc o (e y) o h.choose (hed.trans h.choose_spec.symm)
  · rename_i hn
    have hy : e y ∉ s := fun hy => hn (mem_image.mpr ⟨e y,hy,hed⟩)
    rw [hs (point K (e y)) 0 (by
      intro v hv
      simp [point, show v ≠ e y from fun h => hy (h ▸ hv)]), map_zero]
    rfl

#print axioms QV.Tree.Geometry.characterization
end QV.Tree.Geometry

namespace QV.Tree.Geometry
open Polynomial QV.Dual
variable {V : Type*} {q : ℕ} (G : Geometry V q) [Nonempty V]
variable {K : Type*} [Field K] [CharZero K] [Infinite K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem char_ext (hq : 0 < q) {χ ψ : G.spherical K →ₐ[K] K}
    (h : χ (G.sphere K 1) = ψ (G.sphere K 1)) : χ = ψ := by
  let E : K[X] ≃ₐ[K] G.spherical K := G.presentation hq
  have ex : E X = G.sphere K 1 := Subtype.ext (aeval_X (G.T K 1))
  have e : χ.comp E.toAlgHom = ψ.comp E.toAlgHom := by
    apply Polynomial.algHom_ext
    change χ (E X) = ψ (E X)
    rwa [ex]
  ext b
  obtain ⟨p, rfl⟩ := E.surjective b
  exact DFunLike.congr_fun e p

variable (hq : 0 < q) (a : K) (ha : a^2 = (q : K))

def character (z : Kˣ) : G.spherical K →ₐ[K] K :=
  (atUnit z).comp ((fixed K).val.comp (G.satake hq a ha).toAlgHom)

theorem adjacency_value (z : Kˣ) : G.character hq a ha z (G.sphere K 1) =
    a * ((z : K) + (z : K)⁻¹) := by
  change atUnit z (G.satake hq a ha (G.sphere K 1)).val = _
  rw [G.satake_generator, at_trace]

omit [Infinite K] [IsAlgClosed K] in
include hq ha in
theorem scale_ne : a ≠ 0 := by
  intro e
  have h : (q : K) ≠ 0 := by exact_mod_cast hq.ne'
  exact h (by rw [← ha, e, zero_pow (by decide : 2 ≠ 0)])

theorem all_characters : Function.Surjective (G.character hq a ha) := by
  intro χ
  obtain ⟨z,hz⟩ := parameters a (scale_ne hq a ha) (χ (G.sphere K 1))
  refine ⟨z, G.char_ext hq ?_⟩
  rwa [G.adjacency_value, ← at_trace]

theorem same_character (z w : Kˣ) :
    G.character hq a ha z = G.character hq a ha w ↔ z = w ∨ z = w⁻¹ := by
  constructor
  · intro h
    have e := DFunLike.congr_fun h (G.sphere K 1)
    rw [G.adjacency_value, G.adjacency_value] at e
    have s := mul_left_cancel₀ (scale_ne hq a ha) e
    have hz := z.ne_zero
    have hw := w.ne_zero
    have p : ((z : K) - w) * ((z : K) * w - 1) = 0 := by
      field_simp at s
      linear_combination s
    rcases mul_eq_zero.mp p with h₁ | h₂
    · exact Or.inl (Units.ext (sub_eq_zero.mp h₁))
    · right
      apply Units.ext
      rw [Units.val_inv_eq_inv_val]
      rw [← one_div, eq_div_iff hw]
      exact sub_eq_zero.mp h₂
  · rintro (rfl | rfl)
    · rfl
    · apply G.char_ext hq
      rw [G.adjacency_value, G.adjacency_value]
      simp [add_comm]

theorem euler_polynomial (z : Kˣ) :
    (1 - C (a * (z : K)) * X) * (1 - C (a * (z : K)⁻¹) * X) =
    1 - C (G.character hq a ha z (G.sphere K 1)) * X + C (q : K) * X^2 := by
  rw [G.adjacency_value, ← ha, mul_add, map_add, map_pow]
  have m : C (a * (z : K)) * C (a * (z : K)⁻¹) = C a ^ 2 := by
    rw [← map_mul, mul_mul_mul_comm, mul_inv_cancel₀ z.ne_zero, mul_one, ← sq, map_pow]
  linear_combination X^2 * m

#print axioms QV.Tree.Geometry.all_characters
#print axioms QV.Tree.Geometry.same_character
#print axioms QV.Tree.Geometry.euler_polynomial
end QV.Tree.Geometry
