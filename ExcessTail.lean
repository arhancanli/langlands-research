import Mathlib.Algebra.BigOperators.Group.List.Basic

noncomputable section
namespace QV.Excess

/- A list stores multiplicities of weights 1, 2, ... . At each
cut the full orbit dimension dominates the dimension of the
root subgroup. The tangent projection to the first surviving
weight has smaller rank by the loss at that cut. -/
def mass : List ℕ → ℕ
  | [] => 0
  | n :: t => n + t.sum + mass t

inductive TailDefect : List ℕ → List ℕ → List ℕ → Prop
  | nil : TailDefect [] [] []
  | cons {a n e : ℕ} {as ns es : List ℕ} :
      as.sum ≥ ns.sum + e → TailDefect as ns es →
      TailDefect (a::as) (n::ns) (e::es)

theorem orbit_cut (n tail rank loss upper : ℕ)
    (finite : n + tail ≤ rank + upper) (image : rank + loss ≤ n) :
    tail + loss ≤ upper := by
  omega

theorem mass_index (r : ℕ) (s : List ℕ) :
    mass (r::s) = (r::s).sum + mass s := rfl

theorem mass_total {as ns es : List ℕ} (w : TailDefect as ns es) :
    mass ns + es.sum + as.sum ≤ mass as + ns.sum := by
  induction w with
  | nil => simp [mass]
  | cons h _ ih =>
    simp only [List.sum_cons,mass]
    omega

theorem mass_lower {as ns es : List ℕ} (w : TailDefect as ns es)
    (h : as.sum = ns.sum) :
    mass ns + es.sum ≤ mass as := by
  have := mass_total w
  omega

theorem weight_surplus {as ns es : List ℕ} (h : TailDefect as ns es)
    (same : as.sum = ns.sum) (loss : 0 < es.sum) : mass ns < mass as := by
  have := mass_lower h same
  omega

end QV.Excess
