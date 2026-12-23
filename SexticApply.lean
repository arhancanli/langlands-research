import SexticPair
import SexticTriple
import SexticPlane
import SexticOrders

noncomputable section
namespace QV.Sextic

open MonoidAlgebra

variable {H K M : Type*} [CommMonoid H] [CommRing K]
  [AddCommGroup M] [Module (MonoidAlgebra ℤ H) M]

def line (χ : H) : MonoidAlgebra ℤ H := single χ 1

def LineTest (d : Grade H) (e : M) : Prop :=
  ∀ f : MonoidAlgebra ℤ H, f • e = 0 → ∀ χ, d.wt χ = 0 → f.coeff χ = 0

variable (d : Grade H) (g : H →* K)

theorem apply_pair (r x : H) (hr : d.wt r ≠ 0) (hx : d.wt x = 0)
    (e U N P : M) (ho : LineTest d e)
    (s : e + U + N = 0) (t : e + (line x)^2 • U + line x • N = 0)
    (s' : line r • e + U + P = 0)
    (t' : ((line x)^2*line r) • e + U + line x • P = 0) :
    g x = 1 := by
  by_contra hn
  have hh : d.project g (line x) ≠ 1 := (d.see_zero g x hx).trans_ne hn
  exact no_pair_shift (d.project g) _ _ (d.omit_positive g r hr) hh
    e U N P (d.detects_from_orders g e ho) s t s' t'

theorem apply_triple (r x : H) (hr : d.wt r ≠ 0) (hx : d.wt x = 0)
    (e U V : M) (ho : LineTest d e)
    (s : cubeRow (line r) 1 e U V = 0) (t : cubeRow (line r) (line x) e U V = 0)
    (rs : endChange (line x) U V = 0) : g x = 1 := by
  by_contra hn
  have hh : d.project g (line x) ≠ 1 := (d.see_zero g x hx).trans_ne hn
  exact no_triple_shift (d.project g) _ _ (d.omit_positive g r hr) hh
    e U V (d.detects_from_orders g e ho) s t rs

theorem apply_planes [IsDomain K] (u v x y : H)
    (hu : d.wt u ≠ 0) (hv : d.wt v ≠ 0) (hx : d.wt x = 0) (hy : d.wt y = 0)
    (hx0 : g x ≠ 0)
    (P Q S e : M) (ho : LineTest d e)
    (sq : P + Q + S + (1+line u+line u*line v) • e = 0)
    (sq' : (line x*line y) • P + line y • Q + line x • S +
      (1+(line x)^2*line u+(line y)^2*line u*line v) • e = 0)
    (dual : P + line u • Q + (line u*line v) • S +
      (line u+line u*line v+(line u)^2*line v) • e = 0)
    (rs : endRow (line u) (line v) (line x) (line y) P Q S = 0) :
    g x = 1 ∨ g y = 1 := by
  have hh : d.project g (line x) ≠ 0 := (d.see_zero g x hx).trans_ne hx0
  have h := extreme_plane (d.project g) _ _ _ _ (d.omit_positive g u hu)
    (d.omit_positive g v hv) hh P Q S e (d.detects_from_orders g e ho) sq sq' dual rs
  simpa only [line, d.see_zero g x hx, d.see_zero g y hy] using h


end QV.Sextic
