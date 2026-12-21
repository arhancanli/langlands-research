import RaySpacing
import RayBalance
/-! Injectivity for norm-one points using the residues of the balancing units. -/
noncomputable section
open NumberField FractionalIdeal Finset
open scoped nonZeroDivisors
namespace QV.RayResidue
open QV.RaySpacing QV.RayBalance

variable {K : Type*} [Field K] [NumberField K]
def Near (t B : Ideal (𝓞 K)) (x : K) :=
  spanSingleton (𝓞 K)⁰ (x-1) * (B : FractionalIdeal (𝓞 K)⁰ K) ≤ t

theorem subtract {t B D : Ideal (𝓞 K)} {x y : K}
    (hx : Near t B x) (hy : Near t D y) (u v : (𝓞 K)ˣ)
    (he : Ideal.Quotient.mk t u.val = Ideal.Quotient.mk t v.val) :
    spanSingleton (𝓞 K)⁰ ((u:K)*x-(v:K)*y) *
        (↑(B*D) : FractionalIdeal (𝓞 K)⁰ K) ≤ t := by
  apply spanSingleton_mul_le_iff.mpr
  intro z hz
  obtain ⟨r,hr,rfl⟩ := (mem_coeIdeal _).mp hz
  have h₁ := spanSingleton_mul_le_iff.mp hx _ (mem_coeIdeal_of_mem _ (Ideal.mul_le_left hr))
  have h₂ := spanSingleton_mul_le_iff.mp hy _ (mem_coeIdeal_of_mem _ (Ideal.mul_le_right hr))
  obtain ⟨s,hs,es⟩ := (mem_coeIdeal _).mp h₁
  obtain ⟨q,hq,eq⟩ := (mem_coeIdeal _).mp h₂
  apply (mem_coeIdeal _).mpr
  refine ⟨u.val*s-v.val*q+(u.val-v.val)*r,?_,?_⟩
  · exact t.add_mem (t.sub_mem (t.mul_mem_left _ hs) (t.mul_mem_left _ hq))
      (t.mul_mem_right _ (Ideal.Quotient.eq.mp he))
  · rw [map_add,map_sub,map_mul,map_mul,map_mul,map_sub,es,eq]
    ring

theorem normalized (K : Type*) [Field K] [NumberField K] :
    ∃ R : ℝ, 0 < R ∧ ∀ x : K, |Algebra.norm ℚ x| = 1 → ∃ u : (𝓞 K)ˣ,
       ∀ w : InfinitePlace K, w ((u:K)*x) ≤ R := by
  obtain ⟨R,hR,h⟩ := balance K
  refine ⟨R,hR,fun x hx => ?_⟩
  obtain ⟨u,hu⟩ := h x (by rintro rfl; simp at hx)
  exact ⟨u,by simpa [mean,hx] using hu⟩

theorem injectivity (t : Ideal (𝓞 K)) {B D : Ideal (𝓞 K)} {x y : K}
    {Z R : ℝ} (hx : Near t B x) (hy : Near t D y) (u v : (𝓞 K)ˣ)
    (he : Ideal.Quotient.mk t u.val = Ideal.Quotient.mk t v.val)
    (hb : B ≠ ⊥) (hd : D ≠ ⊥)
    (hz₁ : (Ideal.absNorm B:ℝ) ≤ Z) (hz₂ : (Ideal.absNorm D:ℝ) ≤ Z)
    (h₁ : ∀ w : InfinitePlace K, w ((u:K)*x) ≤ R)
    (h₂ : ∀ w : InfinitePlace K, w ((v:K)*y) ≤ R)
    (hR : 0 ≤ R)
    (hbig : (2*R)^Module.finrank ℚ K * Z^2 < Ideal.absNorm t) :
    (u:K)*x = (v:K)*y := by
  by_contra hne
  have hn : B*D ≠ ⊥ := mul_ne_zero hb hd
  have h := separated t (B*D) hne hn (subtract hx hy u v he) h₁ h₂
  rw [map_mul,Nat.cast_mul] at h
  apply hbig.not_ge
  apply h.trans
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hz₁ hz₂ (by positivity)
     ((Nat.cast_nonneg _).trans hz₁)) (by positivity)

theorem code_bound (K : Type*) [Field K] [NumberField K] :
    ∃ R : ℝ, 0 < R ∧ ∀ (ι : Type*) [Fintype ι] (t : Ideal (𝓞 K)) (Z : ℝ)
      (B : ι → Ideal (𝓞 K)) (x : ι → K) (E : Finset (𝓞 K ⧸ t)),
      (∀ u : (𝓞 K)ˣ, Ideal.Quotient.mk t u.val ∈ E) →
      (∀ i, Near t (B i) (x i)) → (∀ i, |Algebra.norm ℚ (x i)| = 1) →
      (∀ i, B i ≠ ⊥) → (∀ i, (Ideal.absNorm (B i):ℝ) ≤ Z) →
      (∀ i j (u v : (𝓞 K)ˣ), (u:K)*x i = (v:K)*x j → i = j) →
      (2*R)^Module.finrank ℚ K * Z^2 < Ideal.absNorm t → Fintype.card ι ≤ E.card := by
  classical
  obtain ⟨R,hR,h⟩ := normalized K
  refine ⟨R,hR,?_⟩
  intro ι _ t Z B x E hE hn hx hb hz hi hbig
  choose u hu using fun i => h _ (hx i)
  let g : ι → ↥E := fun i => ⟨Ideal.Quotient.mk t (u i).val,hE (u i)⟩
  have hg : Function.Injective g := by
    intro i j he
    apply hi i j (u i) (u j)
    exact injectivity t (hn i) (hn j) (u i) (u j) (congrArg Subtype.val he)
      (hb i) (hb j) (hz i) (hz j) (hu i) (hu j) hR.le hbig
  simpa using Fintype.card_le_of_injective _ hg

end QV.RayResidue
