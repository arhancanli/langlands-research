import ChamberKernel
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Delete one vertex from the word and reinsert it at a cut t. Vertices
with position ≥ t are after the inserted vertex. Ω indexes the remaining
words, ι the incoming edges, with multiplicities by separate indices.
The polynomial ring has one extra variable for the inserted vertex. -/
namespace QV.Chamber.Orders
open Polynomial Finset

structure Insertion (Ω ι R : Type*) where
  incoming : Finset ι
  value : ι → R
  pos : Ω → ι → ℕ
  parent : Ω → ℕ
  root : Ω → ℕ
  other : Ω → R
  target : R

namespace Insertion
variable {Ω ι R : Type*} [CommRing R] (G : Insertion Ω ι R)

noncomputable def term (w : Ω) (t : ℕ) : R[X] :=
  C (G.other w) * ((if G.parent w < t then X - C G.target else 1) *
    ∏ j ∈ G.incoming, if t ≤ G.pos w j then C (G.value j) - X else 1)

def reduced (w : Ω) : R :=
  G.other w * ∏ j ∈ G.incoming,
    if G.parent w ≤ G.pos w j then G.value j - G.target else 1

noncomputable def inserted (f : Ω → ℕ → Prop) : Ideal R[X] :=
  Ideal.span {p | ∃ w t, f w t ∧ G.term w t = p}

def contracted (f : Ω → Prop) : Ideal R :=
  Ideal.span {p | ∃ w, f w ∧ G.reduced w = p}

def base : Ideal R := Ideal.span (Set.range G.other)

theorem term_mem {f : Ω → ℕ → Prop} (w : Ω) (t : ℕ) (ht : f w t) :
    G.term w t ∈ G.inserted f :=
  Ideal.subset_span (show G.term w t ∈ {p | ∃ w t, f w t ∧ G.term w t = p} from ⟨w,t,ht,rfl⟩)

theorem eval_term (w : Ω) (t : ℕ) :
    eval G.target (G.term w t) = G.other w *
      ((if G.parent w < t then 0 else 1) * ∏ j ∈ G.incoming,
        if t ≤ G.pos w j then G.value j - G.target else 1) := by
  change (evalRingHom G.target) _ = _
  simp only [term, map_mul, map_prod, apply_ite (evalRingHom G.target), map_one,
    map_sub, coe_evalRingHom, eval_C, eval_X,sub_self]

theorem adjacent (w : Ω) : eval G.target (G.term w (G.parent w)) = G.reduced w := by
  simp [eval_term,reduced]

theorem divides (w : Ω) (t : ℕ) :
    G.reduced w ∣ eval G.target (G.term w t) := by
  rw [eval_term]
  by_cases h : G.parent w < t
  · simp [h]
  rw [ite_eq_right h,one_mul]
  unfold reduced
  refine mul_dvd_mul_left _ (prod_dvd_prod_of_dvd _ _ ?_)
  intro i _
  split_ifs <;> first | exact dvd_refl _ | exact one_dvd _ | omega

theorem image (F : Ω → ℕ → Prop) (f : Ω → Prop)
    (compat : ∀ w t, t ≤ G.parent w → (F w t ↔ f w)) :
    Ideal.map (evalRingHom G.target) (G.inserted F) = G.contracted f := by
  unfold inserted contracted
  rw [Ideal.map_span]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨w,t,hw,rfl⟩,rfl⟩
    by_cases h : G.parent w < t
    · simp [eval_term,h]
    exact Ideal.mem_of_dvd _ (G.divides w t)
      (Ideal.subset_span (show G.reduced w ∈ {p | ∃ w, f w ∧ G.reduced w = p} from
        ⟨w,(compat w t (le_of_not_gt h)).mp hw,rfl⟩))
  · apply Ideal.span_mono
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨_,⟨w,G.parent w,(compat w _ le_rfl).mpr hw,rfl⟩,G.adjacent w⟩

theorem deleted (F : Ω → ℕ → Prop) :
    G.inserted F ≤ Ideal.map C G.base := by
  apply Ideal.span_le.mpr
  rintro _ ⟨w,t,_,rfl⟩
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem C
    (show G.other w ∈ G.base from Ideal.subset_span (Set.mem_range_self w)))

def bad (b : Ω → Prop) (w : Ω) (t : ℕ) : Prop := b w ∨ G.root w < t

theorem last_word (b : Ω → Prop) (w : Ω) :
    (X - C G.target) * C (G.other w) ∈ G.inserted (G.bad b) := by
  let t := G.parent w + G.root w + G.incoming.sup (G.pos w) + 1
  have hi : ∀ j ∈ G.incoming, ¬ t ≤ G.pos w j := by
    intro j hj
    have := Finset.le_sup (f := G.pos w) hj
    dsimp [t]
    omega
  have hp : G.parent w < t := by dsimp [t]; omega
  have hm := G.term_mem (f := G.bad b) w t (Or.inr (by dsimp [t]; omega))
  have hprod : (∏ j ∈ G.incoming, if t ≤ G.pos w j then C (G.value j) - X else 1) = 1 :=
    prod_eq_one fun j hj => ite_eq_right (hi j hj)
  simpa only [term,ite_eq_left hp,hprod,mul_one,one_mul,mul_comm] using hm

theorem last (b : Ω → Prop) : ∀ r ∈ G.base,
    (X - C G.target) * C r ∈ G.inserted (G.bad b) := by
  intro r hr
  change r ∈ Submodule.span R (Set.range G.other) at hr
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨w,rfl⟩ := hr
    exact G.last_word b w
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,mul_add]; exact Ideal.add_mem _ hx hy
  | smul r x _ hx =>
    rw [smul_eq_mul,map_mul,mul_left_comm]
    exact Ideal.mul_mem_left _ _ hx

theorem contract_class (b : Ω → Prop) (hb : ∀ w, G.root w < G.parent w → b w)
    (p q : R[X]) (hp : p ∈ G.inserted (fun _ _ => True))
    (hq : q ∈ G.inserted (fun _ _ => True)) :
    p-q ∈ G.inserted (G.bad b) ↔ eval G.target p - eval G.target q ∈ G.contracted b := by
  have le : G.inserted (G.bad b) ≤ G.inserted (fun _ _ => True) := by
    apply Ideal.span_mono
    rintro z ⟨w,t,_,e⟩
    exact ⟨w,t,trivial,e⟩
  rw [same_class _ _ _ _ (G.last b) le (G.deleted _) _ _ hp hq]
  rw [G.image (G.bad b) b]
  intro w t ht
  exact ⟨fun h => h.elim id (fun r => hb w (lt_of_lt_of_le r ht)),Or.inl⟩

theorem lift (r : R) (hr : r ∈ G.contracted (fun _ => True)) :
    ∃ p ∈ G.inserted (fun _ _ => True), eval G.target p = r := by
  rw [← G.image (fun _ _ => True) _ (fun _ _ _ => Iff.rfl)] at hr
  have surj : Function.Surjective (evalRingHom G.target) := fun x => ⟨C x,eval_C⟩
  exact (Ideal.mem_map_iff_of_surjective _ surj).mp hr

noncomputable def sinkTerm (w : Ω) (t : ℕ) : R[X] :=
  C (G.other w) * ∏ j ∈ G.incoming, if t ≤ G.pos w j then C (G.value j) - X else 1

noncomputable def sinkIdeal (f : Ω → ℕ → Prop) : Ideal R[X] :=
  Ideal.span {p | ∃ w t, f w t ∧ G.sinkTerm w t = p}

theorem no_outgoing (b : Ω → Prop) :
    G.sinkIdeal (fun _ _ => True) = G.sinkIdeal (G.bad b) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro z ⟨w,t,_,rfl⟩
    let k := G.root w + G.incoming.sup (G.pos w) + 1
    have hi : ∀ j ∈ G.incoming, ¬ k ≤ G.pos w j := by
      intro j hj
      have := Finset.le_sup (f := G.pos w) hj
      dsimp [k]
      omega
    have hm : C (G.other w) ∈ G.sinkIdeal (G.bad b) := by
      apply Ideal.subset_span
      refine ⟨w,k,Or.inr (by dsimp [k]; omega),?_⟩
      have hprod : (∏ j ∈ G.incoming, if k ≤ G.pos w j then C (G.value j) - X else 1) = 1 :=
        prod_eq_one fun j hj => ite_eq_right (hi j hj)
      rw [sinkTerm,hprod,mul_one]
    exact Ideal.mul_mem_right _ _ hm
  · apply Ideal.span_mono
    rintro z ⟨w,t,_,e⟩
    exact ⟨w,t,trivial,e⟩

end Insertion
end QV.Chamber.Orders
