import NearInterpolation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Adjoin.Basic

/-! Linear descent from a dense family to a finite quotient, followed
by coefficient extraction and the final local Nakayama argument. The
hypotheses state precisely which regularity, generation, and kernel
inclusion still have to be supplied by geometry. -/
noncomputable section
namespace QV.Generation

variable {K V X Γ : Type*} [Field K] [AddCommGroup V] [Module K V]

def determining (P : Set (X → K)) (s : Γ → X) : Prop :=
  ∀ p ∈ P, (∀ g, p (s g) = 0) → ∀ x, p x = 0

theorem extend_mem {P : Set (X → K)} {s : Γ → X} (hd : determining P s)
    (S : Submodule K V) (v : X → V) (reg : ∀ l : V →ₗ[K] K, (fun x => l (v x)) ∈ P)
    (h : ∀ g, v (s g) ∈ S) (x : X) : v x ∈ S := by
  by_contra hn
  have hz : S.mkQ (v x) ≠ 0 := mt (Submodule.Quotient.mk_eq_zero S).mp hn
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero K hz
  apply hl
  apply hd _ (reg (l.comp S.mkQ)) _ x
  intro g
  have he : S.mkQ (v (s g)) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (h g)
  simp only [LinearMap.comp_apply, he, map_zero]

variable {D I E : Type*} [CommRing E] [Algebra K E] {n : ℕ}
def evaluateJet (a : D → Fin n → E) (p : D × K) : E :=
  ∑ j, p.2 ^ j.val • a p.1 j

theorem recover_terms {P : Set (D × K → K)} {s : Γ → D × K}
    (hd : determining P s) (S : Submodule K E) (a : D → Fin n → E)
    (reg : ∀ l : E →ₗ[K] K, (fun p => l (evaluateJet a p)) ∈ P)
    (h : ∀ g, evaluateJet a (s g) ∈ S)
    {t : Fin n → K} (ht : Function.Injective t) (d : D) (j : Fin n) :
    a d j ∈ S := by
  refine Nearby.submodule_recover S (x := t) ?_ (a d) ?_ j
  · intro i k hik
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (ht.ne hik.ne'))
  · exact fun i => extend_mem hd S (evaluateJet a) reg h (d,t i)

theorem generate_quotient {P : Set (D × K → K)} {s : Γ → D × K}
    (hd : determining P s) (S : Subalgebra K E) (a : I → D → Fin n → E)
    (reg : ∀ i, ∀ l : E →ₗ[K] K, (fun p => l (evaluateJet (a i) p)) ∈ P)
    (h : ∀ i g, evaluateJet (a i) (s g) ∈ S)
    {t : Fin n → K} (ht : Function.Injective t)
    (gen : Algebra.adjoin K {x | ∃ i d j, a i d j = x} = ⊤) : S = ⊤ := by
  rw [← top_le_iff, ← gen]
  apply Algebra.adjoin_le
  rintro _ ⟨i,d,j,rfl⟩
  exact recover_terms hd S.toSubmodule (a i) (reg i) (h i) ht d j

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra K R]
  [Algebra K B] [Algebra R B] [IsScalarTower K R B] [Module.Finite R B]

theorem lift_quotient (m : Ideal R) (hm : m ≤ Ideal.jacobson ⊥) (q : B →ₐ[K] E)
    (small : ∀ b, q b = 0 → b ∈ m • (⊤ : Submodule R B))
    (full : (q.comp (IsScalarTower.toAlgHom K R B)).range = ⊤) :
    Function.Surjective (algebraMap R B) := by
  let f : R →ₗ[R] B := Algebra.linearMap R B
  suffices Function.Surjective f from this
  apply LinearMap.surjective_of_surjective_comp_mkQ f m hm
  intro z
  refine Submodule.Quotient.induction_on _ z fun b => ?_
  have hb : q b ∈ (q.comp (IsScalarTower.toAlgHom K R B)).range := by
    rw [full]; trivial
  obtain ⟨r,hr⟩ := hb
  refine ⟨r, Submodule.Quotient.eq _ |>.mpr (small _ ?_)⟩
  rw [map_sub]
  exact sub_eq_zero.mpr hr

theorem local_generation {P : Set (D × K → K)} {s : Γ → D × K}
    (hd : determining P s) (m : Ideal R) (hm : m ≤ Ideal.jacobson ⊥)
    (q : B →ₐ[K] E) (small : ∀ b, q b = 0 → b ∈ m • (⊤ : Submodule R B))
    (a : I → D → Fin n → E)
    (reg : ∀ i, ∀ l : E →ₗ[K] K, (fun p => l (evaluateJet (a i) p)) ∈ P)
    (h : ∀ i g, ∃ r : R, q (algebraMap R B r) = evaluateJet (a i) (s g))
    {t : Fin n → K} (ht : Function.Injective t)
    (gen : Algebra.adjoin K {x | ∃ i d j, a i d j = x} = ⊤) :
    Function.Surjective (algebraMap R B) :=
  lift_quotient m hm q small (generate_quotient hd _ a reg h ht gen)

end QV.Generation
