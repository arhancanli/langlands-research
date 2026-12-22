import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace QV.Bands

/-! A common cyclic degree with different gaps and ranks. -/

def place (k g j i b : ℕ) := (j*k+i)*g+b

theorem upper (k g q j i b : ℕ)
    (hj : j < q) (hi : i < k) (hb : b < g) : place k g j i b < k*(q*g) := by
  have step : j*k+i < q*k := by
    have h := Nat.mul_le_mul_right k (show j+1 ≤ q by omega)
    rw [Nat.add_mul, one_mul] at h
    omega
  have h := Nat.mul_le_mul_right g (show j*k+i+1 ≤ q*k by omega)
  rw [Nat.add_mul, one_mul, Nat.mul_comm q k, Nat.mul_assoc k] at h
  unfold place
  omega

theorem recover (x a b g : ℕ) (hb : b < g) (e : x = a*g+b) :
    x/g = a ∧ x%g = b := by
  subst x
  rw [Nat.add_comm, Nat.mul_comm a g, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hb, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  exact ⟨rfl, rfl⟩

theorem unique_cell (k g j i b j' i' b' : ℕ)
    (hi : i < k) (hb : b < g) (hi' : i' < k) (hb' : b' < g)
    (e : place k g j i b = place k g j' i' b') :
    j = j' ∧ i = i' ∧ b = b' := by
  have h := recover (place k g j i b) (j*k+i) b g hb rfl
  have h' := recover (place k g j i b) (j'*k+i') b' g hb' e
  have t := recover (j*k+i) j i k hi rfl
  have t' := recover (j*k+i) j' i' k hi' (h.1.symm.trans h'.1)
  exact ⟨t.1.symm.trans t'.1, t.2.symm.trans t'.2, h.2.symm.trans h'.2⟩

theorem cover (k g q x : ℕ) (hx : x < k*(q*g)) :
    ∃ j i b, j < q ∧ i < k ∧ b < g ∧ place k g j i b = x := by
  have hk : 0 < k := Nat.pos_of_ne_zero (fun he => by simp [he] at hx)
  have hg : 0 < g := Nat.pos_of_ne_zero (fun he => by simp [he] at hx)
  refine ⟨x/g/k,x/g%k,x%g,?_,Nat.mod_lt _ hk,Nat.mod_lt _ hg,?_⟩
  · rw [Nat.div_lt_iff_lt_mul hk, Nat.div_lt_iff_lt_mul hg, Nat.mul_comm q k,
      Nat.mul_assoc]
    exact hx
  · unfold place
    rw [Nat.mul_comm _ k, Nat.div_add_mod, Nat.mul_comm _ g, Nat.div_add_mod]

def shift (k g j b h : ℤ) := j*k*g+b-h

theorem reflect (k g q j b h : ℤ) (center : 2*h + (k-1)*g = 0) :
    shift k g (q-1-j) (g-1-b) h = k*(q*g)-1-shift k g j b h := by
  unfold shift
  linear_combination -center

theorem add_jump (k g j b h i : ℤ) :
    (h+i*g) + shift k g j b h = (j*k+i)*g+b := by
  unfold shift
  ring

theorem opposite_pair (j b n : ℤ) :
    -j + (n-1-b) = n-1-(j+b) := by omega

end QV.Bands
