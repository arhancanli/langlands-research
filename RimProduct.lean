import RimAction
import Mathlib.Algebra.Group.Prod

noncomputable section
namespace QV.Rim

open Function

variable {G H : Type*} [Group G] [Group H] {m : ℕ}

theorem simple_bound {Q : Type*} [Group Q] [Fintype Q] (q : G →* Q)
    (onto : Surjective q)
    (normal : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → N ≤ q.ker) :
    NoSmallIndex G (Fintype.card Q) := by
  intro N hN hne
  let f := (Fintype.equivFin Q).symm
  choose a ha using fun i => onto (f i)
  refine ⟨a, fun i j hij => f.injective ?_⟩
  have hx : q ((a i)⁻¹ * a j) = 1 := normal N hN hne hij
  simpa [ha, inv_mul_eq_one] using hx

theorem product_bound (hg : NoSmallIndex G m) (hh : NoSmallIndex H m) :
    NoSmallIndex (G × H) m := by
  intro N hN hne
  let i₁ : G →* G × H := MonoidHom.inl G H
  let i₂ : H →* G × H := MonoidHom.inr G H
  by_cases h : N.comap i₁ = ⊤
  · have h' : N.comap i₂ ≠ ⊤ := by
      intro hc
      apply hne
      apply top_unique
      rintro ⟨x,y⟩ _
      have a : i₁ x ∈ N := by
        change x ∈ N.comap i₁
        rw [h]; trivial
      have b : i₂ y ∈ N := by
        change y ∈ N.comap i₂
        rw [hc]; trivial
      have : i₁ x * i₂ y ∈ N := N.mul_mem a b
      simpa [i₁, i₂] using this
    obtain ⟨t, ht⟩ := hh (N.comap i₂) (by infer_instance) h'
    refine ⟨fun j => i₂ (t j), fun i j e => ht i j ?_⟩
    simpa [Subgroup.mem_comap] using e
  · obtain ⟨t, ht⟩ := hg (N.comap i₁) (by infer_instance) h
    refine ⟨fun j => i₁ (t j), fun i j e => ht i j ?_⟩
    simpa [Subgroup.mem_comap] using e

/-- Two branch sets contain a point of noncentral inertia in just one
factor. Its normal closure gives the direct product. -/
theorem separated_branch {Γ Q : Type*} [Group Γ] [Group Q]
    (a : Γ →* G) (b : Γ →* H) (q : G →* Q)
    (normal : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → N ≤ q.ker)
    (ha : Surjective a) (hb : Surjective b)
    (g : Γ) (h : b g = 1) (hq : q (a g) ≠ 1) :
    Surjective fun t => (a t, b t) := by
  have hall : b.ker.map a = ⊤ := by
    by_contra he
    exact hq (normal _ (normal_projected a ha b) he ⟨g, h, rfl⟩)
  rintro ⟨x,y⟩
  obtain ⟨t,ht⟩ := hb y
  have ht' : x * (a t)⁻¹ ∈ b.ker.map a := by rw [hall]; trivial
  obtain ⟨s,hs,hs'⟩ := ht'
  change b s = 1 at hs
  exact ⟨s*t, by simp [hs,hs',ht]⟩

end QV.Rim
