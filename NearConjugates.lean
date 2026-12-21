import NearPolynomial
import NearLayers

/-!
The viable coefficient after summing over all conjugates. λ enumerates
the inverse n-th roots. ℓ here is the negative of the leading residue.
-/
noncomputable section
namespace QV.Nearby
open Polynomial Finset

variable {n b j g h : ℕ} {k : Type*} [Field k]

theorem root_reduce {u : k} (hu : u^n=1) (v : ℕ) : u^v=u^(v%n) := by
  calc
    _ = u^(v%n+n*(v/n)) := congrArg (u^·) (Nat.mod_add_div v n).symm
    _ = _ := by rw [pow_add,pow_mul,hu,one_pow,mul_one]

theorem root_unique (hn : 2 ≤ n) (hc : n.Coprime b)
    {u v : k} (hu : u^n=1) (hv : v^n=1) (h : u^b=v^b) : u=v := by
  obtain ⟨d,_,hd⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc.symm hn
  have hp {x : k} (hx : x^n=1) : (x^b)^d=x := by
    rw [← pow_mul, root_reduce hx (b*d), hd, pow_one]
  exact (hp hu).symm.trans ((congrArg (· ^ d) h).trans (hp hv))

theorem root_weight (hn : 0 < n) (hh : 0 < h) (hj : g+j=b)
    (hc : h*b ≡ g [MOD n]) {u : k} (hu : u^n=1) :
    u^j * (u^b)^(h-1) = 1 := by
  have hu' : u ≠ 0 := by
    intro h0; rw [h0,zero_pow hn.ne'] at hu; exact zero_ne_one hu
  have hr : u^(h*b)=u^g := by
    rw [root_reduce hu (h*b),root_reduce hu g,show h*b%n=g%n from hc]
  apply mul_right_cancel₀ (pow_ne_zero b hu')
  rw [mul_assoc, ← pow_succ,Nat.sub_add_cancel hh,← pow_mul,mul_comm b h,
     hr, ← pow_add,add_comm j g, hj,one_mul]

theorem leading_residue (hn : 2 ≤ n) (hc : n.Coprime b)
    {w : Fin n → k} (hw : Function.Injective w) (hu : ∀ i, (w i)^n=1)
    (hh : 0 < h) (hh' : h ≤ n) (hj : g+j=b) (hr : h*b ≡ g [MOD n])
    {l : k} (hl : l ≠ 0) (e : k) :
    (firstChange (fun i => l*(w i)^b) (fun i => e*(w i)^j)).coeff (n-h) =
      (n : k) * (e*l^(h-1)) := by
  have hi : Function.Injective (fun i => l*(w i)^b) := by
    intro i j hij
    exact hw (root_unique hn hc (hu i) (hu j) (mul_left_cancel₀ hl hij))
  have hp : ∀ i, (l*(w i)^b)^n=l^n := by
    intro i
    rw [mul_pow, ← pow_mul,mul_comm b n,pow_mul,hu,one_pow,mul_one]
  rw [first_change_coeff (by omega) hi hp _ hh hh']
  trans ∑ _i : Fin n, e*l^(h-1)
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_pow]
    calc
      _ = e*l^(h-1) * ((w i)^j * ((w i)^b)^(h-1)) := by ring
      _ = _ := by rw [root_weight (by omega) hh hj hr (hu i), mul_one]
  · simp [nsmul_eq_mul]

theorem leading_nonzero (hn : 2 ≤ n) (hc : n.Coprime b)
    {w : Fin n → k} (hw : Function.Injective w) (hu : ∀ i, (w i)^n=1)
    (hh : 0 < h) (hh' : h ≤ n) (hj : g+j=b) (hr : h*b ≡ g [MOD n])
    {l e : k} (hl : l ≠ 0) (he : e ≠ 0) (hp : (n:k) ≠ 0) :
    (firstChange (fun i => l*(w i)^b) (fun i => e*(w i)^j)).coeff (n-h) ≠ 0 := by
  rw [leading_residue hn hc hw hu hh hh' hj hr hl e]
  exact mul_ne_zero hp (mul_ne_zero he (pow_ne_zero _ hl))

end QV.Nearby
