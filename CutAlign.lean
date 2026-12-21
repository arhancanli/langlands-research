import CutMetric

/-! The two conductor comparisons at the two proposed centers suffice. -/
namespace QV.Cut.OrbitDistance
variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]
variable (M : QV.Cut.OrbitDistance G X)

theorem cut_symm (x y : X) (t : ℕ) : M.cut x y t = M.cut y x t := by
  unfold cut
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun i => ?_
  change _ = max t (M.δ (i⁻¹ • y) x)
  rw [M.sym (i • x) y,← M.inv i⁻¹ y (i • x),inv_smul_smul]

theorem two_data (c z : X) (t u : ℕ)
    (h₁ : M.cut c c t = M.cut z c u) (h₂ : M.cut c z t = M.cut z z u) :
    t=u ∧ ∃ a : G, M.δ (a • c) z ≤ t := by
  have hmin := M.cut_min c z t
  have hmin' := M.cut_min z c u
  obtain ⟨a,ha⟩ := M.min_center c z t (by omega)
  obtain ⟨b,hb⟩ := M.min_center z c u (by omega)
  refine ⟨?_,a,ha⟩
  have he : M.cut c z t = M.cut c z u := by
    rw [M.cut_symm c z u]; omega
  have strict (x y : X) (s r : ℕ) (hs : s<r) (g : G) (hg : M.δ (g • x) y ≤ s) :
      M.cut x y s < M.cut x y r := by
    refine Finset.sum_lt_sum (fun i _ => max_le_max_right _ hs.le) ?_
    exact ⟨g, Finset.mem_univ _,by rw [max_eq_left hg, max_eq_left (hg.trans hs.le)]; exact hs⟩
  rcases lt_trichotomy t u with ht|ht|ht
  · exact ((strict c z t u ht a ha).ne he).elim
  · exact ht
  · have h := strict z c u t ht b hb
    rw [M.cut_symm z c u, M.cut_symm z c t] at h
    exact (h.ne he.symm).elim

theorem align (x y c z : X) (t u : ℕ) (hc : M.δ x c ≤ t) (hz : M.δ y z ≤ u)
    (hxc : ∀ g : G, t ≤ M.δ (g • x) c) (hxz : ∀ g : G, t ≤ M.δ (g • x) z)
    (hyc : ∀ g : G, u ≤ M.δ (g • y) c) (hyz : ∀ g : G, u ≤ M.δ (g • y) z)
    (h₁ : M.total x c = M.total y c) (h₂ : M.total x z = M.total y z) :
    t=u ∧ ∃ a : G, M.δ (a • x) y ≤ t := by
  rw [M.total_as_cut x c c t hc hxc, M.total_as_cut y z c u hz hyc] at h₁
  rw [M.total_as_cut x c z t hc hxz, M.total_as_cut y z z u hz hyz] at h₂
  obtain ⟨he,a,ha⟩ := M.two_data c z t u h₁ h₂
  have hu := M.ultra (a • x) (a • c) y
  have hv := M.ultra (a • c) z y
  rw [M.inv] at hu
  rw [M.sym z y] at hv
  exact ⟨he,a,by omega⟩

end QV.Cut.OrbitDistance
