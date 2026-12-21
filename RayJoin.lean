import RayMultiply
import RayAmplify

/-! The product inequality on norm-one ray generators in a number field. -/
noncomputable section
open NumberField FractionalIdeal Finset IsDedekindDomain
open scoped nonZeroDivisors
namespace QV.RayJoin
open QV.RayResidue QV.RayMultiply QV.RayTuple QV.RayAmplify

variable {K : Type*} [Field K] [NumberField K]
variable {α ι β : Type*} [Fintype α] [Fintype ι] [Fintype β]

omit [Fintype α] [Fintype ι] in
theorem net_order (a b : ι → α → ℕ) (x : ι → K) (p : α → HeightOneSpectrum (𝓞 K))
    (hn : ∀ i, |Algebra.norm ℚ (x i)| = 1)
    (ho : ∀ i r, order (p r) (x i) = (a i r:ℤ) - b i r)
    {j : ℕ} (f : Fin j → ι) (r : α) :
    order (p r) (∏ i, x (f i)) = net a b f r := by
  rw [order_product _ _ (fun i => hn (f i))]
  simp only [ho, sum_sub_distrib,net]

theorem residue_products (K : Type*) [Field K] [NumberField K] :
    ∃ R : ℝ, 0 < R ∧ ∀ (α ι : Type*) [Fintype α] [Fintype ι] (a b : ι → α → ℕ) (x : ι → K)
      (p : α → HeightOneSpectrum (𝓞 K))
      (t : Ideal (𝓞 K)) (B : ι → Ideal (𝓞 K)) (Z : ℝ) (E : Finset (𝓞 K ⧸ t)) (j : ℕ),
      (∀ u : (𝓞 K)ˣ, Ideal.Quotient.mk t u.val ∈ E) →
      (∀ i, Near t (B i) (x i)) → (∀ i, |Algebra.norm ℚ (x i)| = 1) →
      (∀ i, B i ≠ ⊥) → (∀ i, (Ideal.absNorm (B i):ℝ) ≤ Z) →
      (∀ i r, order (p r) (x i) = (a i r:ℤ) - b i r) →
      (2*R)^Module.finrank ℚ K * (Z^j)^2 < Ideal.absNorm t →
      (univ.image (net (j:=j) a b)).card ≤ E.card := by
  classical
  obtain ⟨R,hR,h⟩ := code_bound K
  refine ⟨R,hR,?_⟩
  intro α ι _ _ a b x p t B Z E j hE hx hn hb hz ho hbig
  let W := univ.image (net (j:=j) a b)
  have hh (w : ↥W) : ∃ f : Fin j → ι, net a b f = w.val := by
    obtain ⟨f,_,hf⟩ := mem_image.mp w.property
    exact ⟨f,hf⟩
  choose f hf using hh
  let D (w : ↥W) := ∏ i, B (f w i)
  let y (w : ↥W) := ∏ i, x (f w i)
  have h₁ (w : ↥W) : Near t (D w) (y w) := near_product _ _ _ (fun i => hx (f w i)) _
  have h₂ (w : ↥W) : |Algebra.norm ℚ (y w)| = 1 := norm_product _ (fun i => hn (f w i)) _
  have h₃ (w : ↥W) : D w ≠ ⊥ :=
    prod_ne_zero_iff.mpr (fun i _ => hb (f w i))
  have h₄ (w : ↥W) : (Ideal.absNorm (D w):ℝ) ≤ Z^j := by
    rw [show D w = _ from rfl,map_prod,Nat.cast_prod]
    simpa using prod_le_prod₀ (s:=univ)
      (fun i _ => Nat.cast_nonneg (α:=ℝ) (Ideal.absNorm (B (f w i)))) (fun i _ => hz (f w i))
  have h₅ (w w' : ↥W) (u v : (𝓞 K)ˣ) (he : (u:K)*y w = (v:K)*y w') : w = w' := by
    apply Subtype.ext
    rw [← hf w,← hf w']
    funext r
    have he' := congrArg (order (p r)) he
    rw [unit_order,unit_order] at he'
    rw [← net_order a b x p hn ho,← net_order a b x p hn ho]
    exact he'
  have hfinal := h (↥W) t (Z^j) D y E hE h₁ h₂ h₃ h₄ h₅ hbig
  rw [Fintype.card_coe] at hfinal
  exact hfinal

theorem number_field_bound (K : Type*) [Field K] [NumberField K] :
    ∃ R : ℝ, 0 < R ∧ ∀ (α ι β : Type*) [Fintype α] [Fintype ι] [Fintype β] (a b : ι → α → ℕ) (x : ι → K)
      (p : α → HeightOneSpectrum (𝓞 K))
      (t : Ideal (𝓞 K)) (B : ι → Ideal (𝓞 K)) (Z : ℝ) (E : Finset (𝓞 K ⧸ t))
      (j d s : ℕ) (label : ι → β → Fin d → ℕ) (weight : (α → ℕ) → β → ℕ),
      (∀ u : (𝓞 K)ˣ, Ideal.Quotient.mk t u.val ∈ E) →
      (∀ i, Near t (B i) (x i)) → (∀ i, |Algebra.norm ℚ (x i)| = 1) →
      (∀ i, B i ≠ ⊥) → (∀ i, (Ideal.absNorm (B i):ℝ) ≤ Z) →
      (∀ i r, order (p r) (x i) = (a i r:ℤ) - b i r) →
      (∀ i, ∑ r, a i r ≤ s) → (∀ i, ∑ r, b i r ≤ s) →
      (∀ i r, a i r = 0 ∨ b i r = 0) → 0 < d →
      (∀ i l, a i = a l → label i = label l → i = l) →
      (∀ i r, ∑ k, label i r k = weight (a i) r) →
      (∀ i, ∑ r, weight (a i) r ≤ s) → 0 < j →
      (2*R)^Module.finrank ℚ K * (Z^j)^2 < Ideal.absNorm t →
      (Fintype.card ι)^j ≤ E.card * (4*j*d)^(j*s) := by
  obtain ⟨R,hR,h⟩ := residue_products K
  refine ⟨R,hR,?_⟩
  intro α ι β _ _ _ a b x p t B Z E j d s label weight hE hx hn hb hz ho ha hc hcop hd hi ht hs hj hbig
  exact product_lemma a b label weight ha hc hcop hd hi ht hs hj
    (h α ι a b x p t B Z E j hE hx hn hb hz ho hbig)
end QV.RayJoin
