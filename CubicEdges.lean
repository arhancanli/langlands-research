import SixfoldExterior

noncomputable section
namespace QV.Cubic

variable {K : Type*} [CommRing K]

def pairs (a b c d : K) := a*b+a*c+a*d+b*c+b*d+c*d
def sym (a b c d : K) := a^2+b^2+c^2+d^2+pairs a b c d
def cubeEdges (a b c d : K) :=
  QV.Sixfold.e 3 [a*b,a*c,a*d,b*c,b*d,c*d]

set_option maxHeartbeats 800000 in
/-- The twenty three-edge sets consist of four stars, four triangles
and twelve paths. The displayed expression includes repetitions. -/
theorem edge_expansion (a b c d : K) :
    cubeEdges a b c d =
      a*b*c*d*sym a b c d + sym (b*c*d) (a*c*d) (a*b*d) (a*b*c) := by
  simp only [cubeEdges,QV.Sixfold.e,sym,pairs]
  ring

theorem scale_sym (m a b c d : K) :
    sym (m*a) (m*b) (m*c) (m*d) = m^2*sym a b c d := by
  unfold sym pairs
  ring

theorem complement_sums (m a b c d A B C D : K) (hm : m=a*b*c*d)
    (ha : a*A=1) (hb : b*B=1) (hc : c*C=1) (hd : d*D=1) :
    m*A=b*c*d ∧ m*B=a*c*d ∧ m*C=a*b*d ∧ m*D=a*b*c := by
  rw [hm]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination b*c*d*ha
  · linear_combination a*c*d*hb
  · linear_combination a*b*d*hc
  · linear_combination a*b*c*hd

theorem cube_four (m a b c d A B C D : K) (hm : m=a*b*c*d)
    (ha : a*A=1) (hb : b*B=1) (hc : c*C=1) (hd : d*D=1) :
    cubeEdges a b c d = m*sym a b c d + m^2*sym A B C D := by
  obtain ⟨h1,h2,h3,h4⟩ := complement_sums _ _ _ _ _ _ _ _ _ hm ha hb hc hd
  rw [edge_expansion, ← hm, ← scale_sym, h1,h2,h3,h4]

theorem edge_det (a b c d : K) :
    (a*b)*(a*c)*(a*d)*(b*c)*(b*d)*(c*d) = (a*b*c*d)^3 := by ring

theorem dual_edges (m a b c d A B C D : K) (hm : m=a*b*c*d)
    (ha : a*A=1) (hb : b*B=1) (hc : c*C=1) (hd : d*D=1) :
    m*pairs A B C D = pairs a b c d := by
  obtain ⟨h1,h2,h3,h4⟩ := complement_sums _ _ _ _ _ _ _ _ _ hm ha hb hc hd
  unfold pairs
  linear_combination (B+C+D)*h1 + (C+D)*h2 + D*h3 +
    (c*d)*hb + (b*d+a*d)*hc + (b*c+a*c+a*b)*hd

end QV.Cubic
