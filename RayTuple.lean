import RayColor
import RayAllocate
/-! Counting products of reduced pairs with a common norm. -/
noncomputable section
open Finset
namespace QV.RayTuple
open QV.RayAllocate
variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
variable {s j d D H : ℕ}

theorem label_fibre (a : ι → α → ℕ) (label : ι → β → Fin d → ℕ)
    (weight : (α → ℕ) → β → ℕ) (hd : 0 < d)
    (hin : ∀ x y, a x = a y → label x = label y → x = y)
    (ht : ∀ i b, ∑ k, label i b k = weight (a i) b)
    (hs : ∀ i, ∑ b, weight (a i) b ≤ s) (v : α → ℕ) :
    Fintype.card {i : ι // a i = v} ≤ d^s := by
  classical
  by_cases h : ∃ i, a i = v
  · obtain ⟨i, rfl⟩ := h
    let R := {x : ι // a x = a i}
    have h₁ (x : R) (b : β) : ∑ k, label x.val b k = weight (a i) b := by
      rw [ht,x.property]
    have h₂ : Function.Injective (fun x : R => label x.val) :=
      fun x y hxy => Subtype.ext (hin _ _ (x.property.trans y.property.symm) hxy)
    have h₃ := bound (fun x : R => label x.val) _ h₁ h₂
    rw [Fintype.card_fin] at h₃
    exact h₃.trans (Nat.pow_le_pow_right hd (hs i))
  · have hem : IsEmpty {i : ι // a i = v} := ⟨fun i => h ⟨_,i.property⟩⟩
    simp

def net (a b : ι → α → ℕ) (t : Fin j → ι) (p : α) : ℤ :=
  (∑ i, (a (t i) p : ℤ)) - ∑ i, (b (t i) p : ℤ)

omit [Fintype ι] [Fintype α] in
theorem same_total (a b : ι → α → ℕ) (c : α → Bool)
    (hs : ∀ x p, (c p = true → b x p = 0) ∧ (c p = false → a x p = 0))
    {t u : Fin j → ι} (he : net a b t = net a b u) (p : α) :
    ∑ i, a (t i) p = ∑ i, a (u i) p := by
  have h := congrFun he p
  unfold net at h
  cases hc : c p
  · simp [(show ∀ x, a x p = 0 from fun x => (hs x p).2 hc)]
  · simp only [(show ∀ x, b x p = 0 from fun x => (hs x p).1 hc),
       Nat.cast_zero,sum_const_zero,sub_zero] at h
    exact_mod_cast h

omit [Fintype ι] in
theorem numerator_count (a : ι → α → ℕ) (ha : ∀ x, ∑ p, a x p ≤ s)
    (F : Finset (Fin j → ι)) (hj : 0 < j)
    (hs : ∀ t ∈ F, ∀ u ∈ F, ∀ p, ∑ i, a (t i) p = ∑ i, a (u i) p) :
    (F.image (fun t i => a (t i))).card ≤ j ^ (j*s) := by
  classical
  rcases F.eq_empty_or_nonempty with h|⟨u,hu⟩
  · simp [h]
  let P := F.image (fun t i => a (t i))
  let n (p : α) := ∑ i, a (u i) p
  have h₁ (r : ↥P) (p : α) : ∑ i, r.val i p = n p := by
    obtain ⟨t,ht,he⟩ := mem_image.mp r.property
    rw [← he]
    exact hs _ ht _ hu p
  have h₂ : Function.Injective (fun r : ↥P => fun p i => r.val i p) := by
    intro r r' he
    ext i p
    exact congrFun (congrFun he p) i
  have h₃ := bound _ _ h₁ h₂
  rw [Fintype.card_fin,Fintype.card_coe] at h₃
  apply h₃.trans (Nat.pow_le_pow_right hj ?_)
  unfold n
  rw [sum_comm]
  exact (sum_le_sum (fun i _ => ha (u i))).trans (by simp)

theorem tuple_fibre (a : ι → α → ℕ) (F : Finset (Fin j → ι))
    (hf : ∀ v, Fintype.card {x : ι // a x = v} ≤ D)
    (v : Fin j → α → ℕ) :
    (F.filter (fun t => (fun i => a (t i)) = v)).card ≤ D^j := by
  classical
  let L := F.filter (fun t => (fun i => a (t i)) = v)
  let g : ↥L → ∀ i, {x : ι // a x = v i} :=
    fun t i => ⟨t.val i,congrFun (mem_filter.mp t.property).2 i⟩
  have hg : Function.Injective g := by
    intro t u h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  have h := Fintype.card_le_of_injective _ hg
  rw [Fintype.card_coe,Fintype.card_pi] at h
  apply h.trans
  simpa using (Finset.prod_le_prod (s:=univ) (fun (i : Fin j) _ => hf (v i)))

end QV.RayTuple
