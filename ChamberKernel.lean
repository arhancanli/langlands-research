import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Ring

/-! Polynomial elimination for a chamber vertex with one simple outgoing arrow.
J₀ is the order ideal after deleting the vertex and its incident edges.
The inclusions required here come from putting the vertex last and deleting it.
All arguments work with arbitrary coefficient rings. -/
namespace QV.Chamber
open Polynomial

variable {R : Type*} [CommRing R]

theorem subtract_value (a : R) (J₀ : Ideal R) (bad : Ideal R[X])
    (last : ∀ r ∈ J₀, (X - C a) * C r ∈ bad)
    (f : R[X]) (h : f ∈ Ideal.map C J₀) :
    eval a f ∈ J₀ ∧ f - C (eval a f) ∈ bad := by
  let K : Ideal R[X] := {
    carrier := {p | eval a p ∈ J₀ ∧ p - C (eval a p) ∈ bad}
    zero_mem' := by simp
    add_mem' := by
      intro p q hp hq
      simp only [Set.mem_ofPred_eq,eval_add,map_add] at *
      refine ⟨J₀.add_mem hp.1 hq.1,?_⟩
      convert bad.add_mem hp.2 hq.2 using 1
      ring
    smul_mem' := by
      intro g p hp
      change eval a p ∈ J₀ ∧ p - C (eval a p) ∈ bad at hp
      change eval a (g*p) ∈ J₀ ∧ g*p - C (eval a (g*p)) ∈ bad
      rw [eval_mul,map_mul]
      refine ⟨J₀.mul_mem_left _ hp.1,?_⟩
      obtain ⟨t,ht⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := g)
      have eq : g*p - C (eval a g)*C (eval a p) =
          g*(p - C (eval a p)) + t*((X-C a)*C (eval a p)) := by
        rw [show t*((X-C a)*C (eval a p)) =
            ((X-C a)*t)*C (eval a p) by ring, ← ht]
        ring
      rw [eq]
      exact bad.add_mem (bad.mul_mem_left g hp.2)
        (bad.mul_mem_left t (last _ hp.1)) }
  have hk : Ideal.map C J₀ ≤ K := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change eval a (C r) ∈ J₀ ∧ C r - C (eval a (C r)) ∈ bad
    simpa
  exact hk h

theorem on_kernel (a : R) (J₀ : Ideal R) (bad : Ideal R[X])
    (last : ∀ r ∈ J₀, (X - C a) * C r ∈ bad)
    (f : R[X]) (h : f ∈ Ideal.map C J₀) (zero : eval a f = 0) : f ∈ bad := by
  simpa [zero] using (subtract_value a J₀ bad last f h).2

theorem specialization_iff (a : R) (J₀ : Ideal R) (all bad : Ideal R[X])
    (last : ∀ r ∈ J₀, (X - C a) * C r ∈ bad)
    (le : bad ≤ all) (deleted : all ≤ Ideal.map C J₀)
    (f : R[X]) (hf : f ∈ all) :
    f ∈ bad ↔ eval a f ∈ Ideal.map (evalRingHom a) bad := by
  have surj : Function.Surjective (evalRingHom a) := fun r => ⟨C r,eval_C⟩
  rw [Ideal.mem_map_iff_of_surjective _ surj]
  constructor
  · exact fun h => ⟨f,h,rfl⟩
  · rintro ⟨g,hg,he⟩
    change eval a g = eval a f at he
    have hfg := on_kernel a J₀ bad last (f-g)
      (deleted (all.sub_mem hf (le hg))) (by rw [eval_sub,he,sub_self])
    simpa using bad.add_mem hfg hg

theorem same_class (a : R) (J₀ : Ideal R) (all bad : Ideal R[X])
    (last : ∀ r ∈ J₀, (X - C a) * C r ∈ bad)
    (le : bad ≤ all) (deleted : all ≤ Ideal.map C J₀)
    (f g : R[X]) (hf : f ∈ all) (hg : g ∈ all) :
    f-g ∈ bad ↔ eval a f - eval a g ∈ Ideal.map (evalRingHom a) bad := by
  rw [specialization_iff a J₀ all bad last le deleted _ (all.sub_mem hf hg),eval_sub]

end QV.Chamber
