import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Pi.Basic

noncomputable section
namespace QV.Rim

/-! More than equality of the nilpotence indices is needed to
transfer the monodromy condition. Blockwise copying and an explicit
change of coordinates transport the whole tensor-sum operator. -/

variable {A B I J : Type*} {k : Type*} [CommRing k]

def Transport {U V : Type*} (m : U → U → k) (n : V → V → k) (e : U ≃ V) : Prop :=
  ∀ i j, m i j = n (e i) (e j)

open Classical in
def tensorSum (m : A → A → k) (n : B → B → k) :
    A × B → A × B → k :=
  fun u v => (if u.2 = v.2 then m u.1 v.1 else 0) +
    (if u.1 = v.1 then n u.2 v.2 else 0)

theorem swap_transport (m : A → A → k) (n : B → B → k) :
    Transport (tensorSum m n) (tensorSum n m) (Equiv.prodComm A B) := by
  rintro ⟨i,j⟩ ⟨s,t⟩
  by_cases ha : i = s <;> by_cases hb : j = t <;> simp [tensorSum, add_comm, ha, hb]

theorem transport_product {m : A → A → k} {n : B → B → k}
    {m' : I → I → k} {n' : J → J → k}
    (e : A ≃ I) (f : B ≃ J)
    (he : Transport m m' e) (hf : Transport n n' f) :
    Transport (tensorSum m n) (tensorSum m' n') (Equiv.prodCongr e f) := by
  rintro ⟨i,j⟩ ⟨s,t⟩
  unfold Transport at he hf
  by_cases ha : i = s <;> by_cases hb : j = t <;>
    simp [tensorSum, Equiv.prodCongr, he, hf, ha, hb]

theorem transfer_finite (m : A → A → k) (m' : J → J → k)
    (e : A ≃ J) (he : Transport m m' e) (f : B ≃ I) :
    Transport (tensorSum m (0 : B → B → k))
      (tensorSum (0 : I → I → k) m')
      ((Equiv.prodCongr e f).trans (Equiv.prodComm J I)) := by
  rintro ⟨i,j⟩ ⟨s,t⟩
  unfold Transport at he
  by_cases ha : i = s <;> by_cases hb : j = t <;>
    simp [tensorSum, Equiv.prodCongr, he, ha, hb]

theorem nonzero_persists [Nonempty B] (m : A → A → k)
    (i j : A) (h : m i j ≠ 0) :
    tensorSum m (0 : B → B → k) ≠ 0 := by
  intro he
  obtain ⟨b⟩ := ‹Nonempty B›
  have hx := congrFun (congrFun he (i,b)) (j,b)
  exact h (by simpa [tensorSum] using hx)

end QV.Rim
