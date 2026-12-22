import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

/-! The two lists of ordered differences occur in one polynomial. No
matching of the two lists, or even their separation, is presumed. -/
noncomputable section
namespace QV.Rigidity
open Finset Polynomial
variable {K I : Type} [Field K] [Fintype I]
abbrev Weight (I K : Type) := Bool → I → K

def diff (p : Weight I K) (t : Bool × I × I) :=
  p t.1 t.2.1 - p t.1 t.2.2

def deltas (p : Weight I K) := univ.val.map (diff p)
def factor (p : Weight I K) : K[X] :=
  ((deltas p).map fun x => X - C x).prod

theorem recover_deltas {p q : Weight I K} (h : factor p = factor q) :
    deltas p = deltas q := by
  simpa only [factor,roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots h

theorem diff_mem (q : Weight I K) (b : Bool) (i j : I) : q b i - q b j ∈ deltas q :=
  Multiset.mem_map.mpr ⟨(b,i,j),mem_univ _,rfl⟩

theorem transfer_differences {p q : Weight I K} (h : factor p = factor q)
    (P : K → Prop) (hp : ∀ b i j, P (p b i - p b j)) (b : Bool) (i j : I) :
    P (q b i - q b j) := by
  have e := diff_mem q b i j
  rw [← recover_deltas h] at e
  obtain ⟨⟨c,k,l⟩,_,he⟩ := Multiset.mem_map.mp e
  rw [← he]
  exact hp c k l

variable [DecidableEq K]
def ties (p : Weight I K) := univ.filter fun t => 0 = diff p t

theorem ties_card (p : Weight I K) : (ties p).card = (deltas p).count 0 := by
  simp only [ties,deltas,Multiset.count_map,Finset.card_def,
    Finset.filter_val]

theorem regular_transfer {p q : Weight I K} (h : factor p = factor q)
    (hp : ∀ b, Function.Injective (p b)) (b : Bool) : Function.Injective (q b) := by
  have sub : ties p ⊆ ties q := by
    rintro ⟨c,i,j⟩ hx
    have e : p c i - p c j = 0 := (mem_filter.mp hx).2.symm
    have he := hp c (sub_eq_zero.mp e)
    subst j
    exact mem_filter.mpr ⟨mem_univ _,(sub_self _).symm⟩
  have he : ties p = ties q := eq_of_subset_of_card_le sub (by
    rw [ties_card,ties_card,recover_deltas h])
  intro i j e
  have hx : (b,i,j) ∈ ties p := by
    rw [he]
    exact mem_filter.mpr ⟨mem_univ _,(sub_eq_zero.mpr e).symm⟩
  exact hp b (sub_eq_zero.mp (mem_filter.mp hx).2.symm)

def anchored (p : Weight I K) (i₀ : I) (b : Bool) (i : I) := p b i - p b i₀

theorem delta_bound (p : Weight I K) :
    (deltas p).toFinset.card ≤ 2 * (Fintype.card I * Fintype.card I) := by
  apply le_trans (Multiset.toFinset_card_le (deltas p))
  simp [deltas]

theorem profile_bound {Ω : Type} [Fintype Ω] (p : Weight I K) (q : Ω → Weight I K)
    (i₀ : I) (he : ∀ x, factor p = factor (q x))
    (hi : Function.Injective fun x => anchored (q x) i₀) :
    Fintype.card Ω ≤ (2 * (Fintype.card I * Fintype.card I))^(Fintype.card I*2) := by
  classical
  let S := (deltas p).toFinset
  have hm (x : Ω) (b : Bool) (i : I) : anchored (q x) i₀ b i ∈ S := by
    exact Multiset.mem_toFinset.mpr (by rw [recover_deltas (he x)]; exact diff_mem _ b i i₀)
  let f : Ω → Bool → I → ↥S := fun x b i => ⟨_,hm x b i⟩
  have hf : Function.Injective f := by
    intro x y h
    apply hi
    funext b i
    exact congrArg Subtype.val (congrFun (congrFun h b) i)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,
    ← pow_mul] at hc
  exact hc.trans (Nat.pow_le_pow_left (delta_bound p) _)

end QV.Rigidity
