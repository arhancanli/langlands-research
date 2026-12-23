import SexticMatrix
import Mathlib.Tactic.ByContra

noncomputable section
namespace QV.Sextic

variable {R M T : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [CommRing T] [IsDomain T]

def endRow (u v x y : R) (P Q S : M) : M :=
  (x*(x-y)) • P + (v*y*(y-x)) • P +
  (x*(1-y)) • Q + (u*v*x*y*(y-1)) • Q +
  (v*y*(1-x)) • S + (u*v*x*y*(x-1)) • S

theorem plane_relations (u v x y : R) (P Q S e : M)
    (sq : P + Q + S + (1+u+u*v) • e = 0)
    (sq' : (x*y) • P + y • Q + x • S + (1+x^2*u+y^2*u*v) • e = 0)
    (dual : P + u • Q + (u*v) • S + (u+u*v+u^2*v) • e = 0)
    (rs : endRow u v x y P Q S = 0) :
    ∀ i, ∑ j, comparison u v x y i j • ![P,Q,S,e] j = 0 := by
  intro i
  fin_cases i <;> simp [comparison, Fin.sum_univ_succ]
  · simpa [add_assoc] using dual
  · simpa [add_assoc] using sq
  · simpa [add_assoc] using sq'
  · simpa [endRow, add_smul, add_assoc, sub_smul] using rs

theorem extreme_plane (φ : R →+* T) (u v x y : R)
    (hu : φ u = 0) (hv : φ v = 0) (hx : φ x ≠ 0)
    (P Q S e : M) (he : Detects φ e)
    (sq : P + Q + S + (1+u+u*v) • e = 0)
    (sq' : (x*y) • P + y • Q + x • S + (1+x^2*u+y^2*u*v) • e = 0)
    (dual : P + u • Q + (u*v) • S + (u+u*v+u^2*v) • e = 0)
    (rs : endRow u v x y P Q S = 0) :
    φ x = 1 ∨ φ y = 1 := by
  by_contra! h
  exact three_distinct_excluded φ u v x y hu hv hx h.1 h.2 ![P,Q,S,e] he
    (plane_relations u v x y P Q S e sq sq' dual rs)

/-- Evaluations can see any two specified nontrivial characters
at a common argument. No cyclicity assumption is needed. -/
theorem joint_witness {G K : Type*} [Monoid G] [Monoid K]
    (x y : G →* K) (hx : x ≠ 1) (hy : y ≠ 1) :
    ∃ g, x g ≠ 1 ∧ y g ≠ 1 := by
  obtain ⟨a,ha⟩ : ∃ g, x g ≠ 1 := by
    by_contra! h
    exact hx (MonoidHom.ext h)
  obtain ⟨b,hb⟩ : ∃ g, y g ≠ 1 := by
    by_contra! h
    exact hy (MonoidHom.ext h)
  by_cases h : y a = 1
  · by_cases h' : x b = 1
    · exact ⟨a*b, by simpa [h'] using ha, by simpa [h] using hb⟩
    · exact ⟨b,h',hb⟩
  · exact ⟨a,ha,h⟩


end QV.Sextic
