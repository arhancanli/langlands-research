import FormulaLink

/-! The colon identity (f) : (u) = (f, det H).
All regularity assumptions are explicit. The ambient ideal permits induction
by removing one coordinate at a time. -/
namespace QV.Formula.Link
open Matrix
variable {R : Type*} [CommRing R] {n : ℕ}

theorem descend (J : Ideal R) (p t a b : R) (hp : regular J p) (hb : a*t-b*p ∈ J)
    (x : R) (hx : a*x ∈ addOne J p) : b*x ∈ addOne J t := by
  obtain ⟨c,hc⟩ := mem_addOne.mp hx
  apply mem_addOne.mpr
  refine ⟨c,hp _ ?_⟩
  have h := J.sub_mem (J.mul_mem_left t hc) (J.mul_mem_left x hb)
  convert h using 1
  ring

theorem ascend (J : Ideal R) (p t a b d e c : R)
    (ht : regular J t) (hb : a*t-b*p ∈ J)
    (he : e*p-d*t ∈ J) (hc : b-c*e ∈ addOne J t) :
    a-c*d ∈ addOne J p := by
  obtain ⟨v,hv⟩ := mem_addOne.mp hc
  apply mem_addOne.mpr
  refine ⟨v,ht _ ?_⟩
  have h := J.add_mem (J.add_mem hb (J.mul_mem_left p hv)) (J.mul_mem_left c he)
  convert h using 1
  ring

theorem colon_upper (B : Ideal R) (f u : Fin n → R) (H : Matrix (Fin n) (Fin n) R)
    (rel : ∀ i, f i - (H *ᵥ u) i ∈ B) (reg : mixed B f u)
    (a : R) (ha : ∀ i, a * u i ∈ addVec B f) :
    ∃ c : R, a - c * H.det ∈ addVec B f := by
  induction n generalizing B a with
  | zero => exact ⟨a,by simp⟩
  | succ n ih =>
    let J := addVec B (f ∘ Fin.succ)
    rw [mixed] at reg
    have hf (i : Fin (n+1)) : a * u i ∈ addOne J (f 0) := by
      have := ha i
      rwa [vec_succ] at this
    obtain ⟨b,hb⟩ := mem_addOne.mp (hf 0)
    have ht (i : Fin n) :
        b * (u ∘ Fin.succ) i ∈ addVec (addOne B (u 0)) (f ∘ Fin.succ) := by
      rw [vec_one]
      exact descend J (f 0) (u 0) a b reg.1 hb _ (hf i.succ)
    obtain ⟨c,hc⟩ := ih (addOne B (u 0)) _ _ _ (tail_relation B f u H rel)
      reg.2.2 b ht
    rw [vec_one] at hc
    rw [vec_succ]
    exact ⟨c, ascend J (f 0) (u 0) a b _ _ c reg.2.1 hb (det_corner B f u H rel) hc⟩

theorem colon_iff (B : Ideal R) (f u : Fin n → R) (H : Matrix (Fin n) (Fin n) R)
    (rel : ∀ i, f i - (H *ᵥ u) i ∈ B) (reg : mixed B f u) (a : R) :
    (∀ i, a * u i ∈ addVec B f) ↔ a ∈ addOne (addVec B f) H.det := by
  refine ⟨fun ha => mem_addOne.mpr (colon_upper B f u H rel reg a ha),?_⟩
  intro ha i
  obtain ⟨c,hc⟩ := mem_addOne.mp ha
  let J := addVec B f
  have h := J.add_mem (J.mul_mem_left (u i) hc) (J.mul_mem_left c (det_in B f u H rel i))
  convert h using 1
  ring

theorem restriction_ideal (B : Ideal R) (f u : Fin n → R) (H : Matrix (Fin n) (Fin n) R)
    (rel : ∀ i, f i - (H *ᵥ u) i ∈ B) (reg : mixed B f u) (a : R) :
    (∃ z, (∀ i, z * u i ∈ addVec B f) ∧ a-z ∈ addVec B u) ↔
      a ∈ addOne (addVec B u) H.det := by
  constructor
  · rintro ⟨z,hz,ha⟩
    obtain ⟨c,hc⟩ := colon_upper B f u H rel reg z hz
    have le : addVec B f ≤ addVec B u := by
      refine sup_le (vec_mono _ _) (Ideal.span_le.mpr ?_)
      rintro _ ⟨i,rfl⟩
      have h := (addVec B u).add_mem (vec_mono B u (rel i))
        (matrix_into _ H u (vec_entry B u) i)
      simpa using h
    apply mem_addOne.mpr
    exact ⟨c,by simpa using (addVec B u).add_mem ha (le hc)⟩
  · intro h
    obtain ⟨c,hc⟩ := mem_addOne.mp h
    exact ⟨c*H.det,fun i => by rw [mul_assoc]; exact
      (addVec B f).mul_mem_left _ (det_in B f u H rel i),hc⟩

end QV.Formula.Link
