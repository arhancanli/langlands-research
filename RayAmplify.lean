import RayTuple
/-! The short-ratio product bound including repeated factors. -/
noncomputable section
open Finset
namespace QV.RayAmplify
open QV.RayTuple QV.RayAllocate QV.RayColor
variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
variable {s j d D H : ℕ}

theorem signed_fibre (a b : ι → α → ℕ) (ha : ∀ i, ∑ p, a i p ≤ s)
    (hf : ∀ v, Fintype.card {x : ι // a x = v} ≤ D)
    (c : α → Bool)
    (hs : ∀ x p, (c p = true → b x p = 0) ∧ (c p = false → a x p = 0))
    (hj : 0 < j) (w : α → ℤ) :
    (univ.filter (fun t : Fin j → ι => net a b t = w)).card ≤ D^j * j^(j*s) := by
  classical
  let F := univ.filter (fun t : Fin j → ι => net a b t = w)
  have h : F.card ≤ D^j * (F.image fun t i => a (t i)).card :=
    finite_fibres _ _ _ fun v _ => tuple_fibre a F hf v
  apply h.trans
  apply Nat.mul_le_mul_left
  refine numerator_count a ha F hj ?_
  intro t ht u hu
  exact same_total a b c hs ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm)

theorem one_colour (a b : ι → α → ℕ) (ha : ∀ i, ∑ p, a i p ≤ s)
    (hf : ∀ v, Fintype.card {x : ι // a x = v} ≤ D)
    (c : α → Bool)
    (hs : ∀ x p, (c p = true → b x p = 0) ∧ (c p = false → a x p = 0))
    (hj : 0 < j) (hH : (univ.image (net (j:=j) a b)).card ≤ H) :
    (Fintype.card ι)^j ≤ (D^j * j^(j*s)) * H := by
  classical
  have h := finite_fibres univ (net (j:=j) a b) _ (fun w _ => signed_fibre a b ha hf c hs hj w)
  rw [card_univ,Fintype.card_fun,Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_left _ hH)

theorem power_bound (a b : ι → α → ℕ)
    (ha : ∀ i, ∑ p, a i p ≤ s) (hb : ∀ i, ∑ p, b i p ≤ s)
    (hcop : ∀ i p, a i p = 0 ∨ b i p = 0)
    (hf : ∀ v, Fintype.card {x : ι // a x = v} ≤ d^s)
    (hj : 0 < j) (hH : (univ.image (net (j:=j) a b)).card ≤ H) :
    (Fintype.card ι)^j ≤ H * (4*j*d)^(j*s) := by
  classical
  obtain ⟨c,r,hr,hc⟩ := split_rows a b ha hb hcop
  let A (x : ↥r) := a x.val
  let B (x : ↥r) := b x.val
  have hsub : univ.image (net (j:=j) A B) ⊆ univ.image (net (j:=j) a b) := by
    intro w hw
    obtain ⟨t,_,he⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨(fun i => (t i).val),mem_univ _,he⟩
  have hf' (v) : Fintype.card {x : ↥r // A x = v} ≤ d^s := by
    refine le_trans (Fintype.card_le_of_injective
      (fun x : {x : ↥r // A x = v} => (⟨x.val.val,x.property⟩ : {x : ι // a x = v})) ?_) (hf v)
    exact fun x y he => Subtype.ext (Subtype.ext (congrArg (fun z : {x : ι // a x = v} => z.val) he))
  have ht := one_colour A B (fun x => ha x.val) hf' c
    (fun x => hc x.val x.property) hj ((card_le_card hsub).trans hH)
  rw [Fintype.card_coe] at ht
  calc
    _ ≤ (4^s*r.card)^j := Nat.pow_le_pow_left hr j
    _ = (4^s)^j*r.card^j := mul_pow _ _ _
    _ ≤ (4^s)^j * (((d^s)^j * j^(j*s)) * H) := Nat.mul_le_mul_left _ ht
    _ = _ := by
      rw [← pow_mul,← pow_mul,Nat.mul_comm s j,mul_pow,mul_pow]
      ring

theorem product_lemma (a b : ι → α → ℕ) (label : ι → β → Fin d → ℕ)
    (weight : (α → ℕ) → β → ℕ)
    (ha : ∀ i, ∑ p, a i p ≤ s) (hb : ∀ i, ∑ p, b i p ≤ s)
    (hcop : ∀ i p, a i p = 0 ∨ b i p = 0)
    (hd : 0 < d)
    (hin : ∀ x y, a x = a y → label x = label y → x = y)
    (ht : ∀ i r, ∑ k, label i r k = weight (a i) r)
    (hs : ∀ i, ∑ r, weight (a i) r ≤ s)
    (hj : 0 < j) (hH : (univ.image (net (j:=j) a b)).card ≤ H) :
    (Fintype.card ι)^j ≤ H * (4*j*d)^(j*s) :=
  power_bound a b ha hb hcop (label_fibre a label weight hd hin ht hs) hj hH

end QV.RayAmplify
