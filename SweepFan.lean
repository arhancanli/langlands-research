import PassageFan

noncomputable section
namespace QV.Sweep

/-! Corner comparisons on a single fan, with maps between the
coefficient objects. The finite diagrams may contain shift maps. -/

open QV.Passage
universe u v w

structure Shape where
  Obj : Type u
  Arr : Type v
  src : Arr → Obj
  dst : Arr → Obj

structure Diagram (I : Shape.{u,v}) where
  obj : I.Obj → Type w
  map : (i : I.Arr) → obj (I.src i) → obj (I.dst i)

variable {I : Shape.{u,v}}

structure Change (A B : Diagram.{u,v,w} I) where
  equiv : ∀ i, A.obj i ≃ B.obj i
  comm : ∀ j x, equiv _ (A.map j x) = B.map j (equiv _ x)

def join {A B C : Diagram.{u,v,w} I} (e : Change A B) (h : Change B C) :
    Change A C where
  equiv i := (e.equiv i).trans (h.equiv i)
  comm j x := by simp only [Equiv.trans_apply, e.comm, h.comm]

def reverse {A B : Diagram.{u,v,w} I} (e : Change A B) : Change B A where
  equiv i := (e.equiv i).symm
  comm j x := by
    apply (e.equiv _).injective
    simp only [Equiv.apply_symm_apply, e.comm]

theorem compare {s : List Test} (l r : Ray → Diagram.{u,v,w} I)
    (corner : ∀ a b, sector s a b → Nonempty (Change (r a) (l b)))
    (cross : ∀ a b, Nonempty (Change (l (mid a b)) (r (mid a b))))
    {a b : Ray} (h : Fan s a b) : Nonempty (Change (r a) (l b)) := by
  induction h with
  | atom a b h => exact corner a b h
  | cut a b _ _ h1 h2 =>
    exact ⟨join (join h1.some (cross a b).some) h2.some⟩

theorem simultaneous (s : List Test) (l r : Ray → Diagram.{u,v,w} I)
    (corner : ∀ a b, sector s a b → Nonempty (Change (r a) (l b)))
    (cross : ∀ a b, Nonempty (Change (l (mid a b)) (r (mid a b)))) :
    Nonempty (Change (r ⟨1,0⟩) (l ⟨0,1⟩)) :=
  compare l r corner cross (resolve s)

theorem index_one (a b : Ray) (h : regular a b)
    (e : ℕ) (ha : e ∣ a.x) (hb : e ∣ b.x) : e = 1 := by
  have hm := Nat.dvd_sub (dvd_mul_of_dvd_left ha b.y) (dvd_mul_of_dvd_right hb a.y)
  unfold regular at h
  rw [h, Nat.add_sub_cancel] at hm
  exact Nat.eq_one_of_dvd_one hm

-- A filtration by residue coefficient layers.
theorem single_subdivision (ok : ℕ → Prop) (one : ok 1)
    (ext : ∀ r s, ok r → ok s → ok (r+s)) (n : ℕ) : ok (n+1) := by
  induction n with
  | zero => exact one
  | succ _ h => exact ext _ _ h one

end QV.Sweep
