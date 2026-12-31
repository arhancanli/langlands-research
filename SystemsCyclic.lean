import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

noncomputable section
namespace QV.Systems

variable {G Q A : Type} [Group G] [Group Q]

theorem cyclic_cover (φ : G →* Q) (x : G) :
    ∃ H : Subgroup Q, IsCyclic H ∧ x ∈ H.comap φ :=
  ⟨Subgroup.zpowers (φ x), Subgroup.isCyclic_zpowers _, Subgroup.mem_zpowers _⟩

theorem on_cyclic_preimages (φ : G →* Q) (t u : G → A)
    (h : ∀ H : Subgroup Q, IsCyclic H → ∀ x ∈ H.comap φ, t x = u x) : t = u := by
  funext g
  obtain ⟨H,hH,hg⟩ := cyclic_cover φ g
  exact h H hH g hg

theorem cyclic_gluing (φ : G →* Q) (t : ∀ H : Subgroup Q, H.comap φ → A)
    (h : ∀ H K : Subgroup Q, IsCyclic H → IsCyclic K →
      ∀ x : G, ∀ a : x ∈ H.comap φ, ∀ b : x ∈ K.comap φ, t H ⟨x,a⟩ = t K ⟨x,b⟩) :
    ∃! u : G → A, ∀ H : Subgroup Q, IsCyclic H →
      ∀ x : H.comap φ, u x = t H x := by
  let Hx (x : G) := Subgroup.zpowers (φ x)
  let hx (x : G) : x ∈ (Hx x).comap φ := Subgroup.mem_zpowers _
  refine ⟨fun x => t (Hx x) ⟨x,hx x⟩, ?_, ?_⟩
  · intro H c x
    exact h (Hx x) H (Subgroup.isCyclic_zpowers _) c _ _ _
  · intro u hu
    funext x
    exact hu (Hx x) (Subgroup.isCyclic_zpowers _) ⟨x,hx x⟩

/-- Equality of traces on cyclic preimages also compares all power traces.
In a Weil--Deligne application the extra index can name a monodromy kernel. -/
theorem cyclic_power_traces (φ : G →* Q) (t u : ℕ → G → A)
    (h : ∀ H : Subgroup Q, IsCyclic H →
      ∀ m x, x ∈ H.comap φ → t m x = u m x) (m r : ℕ) (x : G) :
    t m (x^r) = u m (x^r) := by
  have he := on_cyclic_preimages φ (t m) (u m) (fun H c y hy => h H c m y hy)
  rw [he]

end QV.Systems
