import BreakAction

/-! Irreducibility and inequivalence as complex representations.
The same y-coordinate projects onto any one of the three lines. -/

noncomputable section
namespace QV.Breaks
open AddChar ZMod Finset

def vec (i : I₃) : V₃ := Pi.single i 1

theorem vec_ne_zero (i : I₃) : vec i ≠ 0 := by
  intro h
  have he := congrFun h i
  simp [vec] at he

theorem decomposition (v : V₃) : (∑ i, v i • vec i) = v := by
  funext j
  simp [Finset.sum_apply,vec,Pi.single_apply]

theorem shifted (e : k) (i j : I₃) :
    rep e ⟨0,0,i-j⟩ (vec i) = vec j := by
  funext t
  have he : t+(i-j)=i ↔ t=j := by
    have h' : t+(i-j) = t-j+i := by abel
    rw [h', add_eq_right, sub_eq_zero]
  simp [rep_apply,phase,vec,Pi.single_apply,he]

theorem one_line (e : k) (v : V₃) (i : I₃) :
    (∑ y : k, stdAddChar (-(3*rot i^2*y)) • rep e ⟨0,y,0⟩ v) =
      (7*v i) • vec i := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rep_apply, phase,
    mul_zero, add_zero, ← mul_assoc, ← map_add_eq_mul, ← sum_mul]
  have ht (y : k) : -(3 * rot i ^ 2 * y) + 3 * rot j ^ 2 * y =
      y * (3 * rot j ^ 2 - 3 * rot i ^ 2) := by ring
  simp only [ht, sum_mulShift _ (isPrimitive_stdAddChar _), vec, Pi.single_apply]
  by_cases h : j = i
  · subst j
    simp [ZMod.card]
  · have h' := sub_ne_zero.mpr (mt (rot_inj j i) h)
    simp [h,h']

theorem cubic_irreducible (e : k) : (rep e).IsIrreducible := by
  let _ : Nontrivial (Subrepresentation (rep e)) :=
    ⟨⟨⊥,⊤, fun he =>
       (bot_ne_top : (⊥ : Submodule ℂ V₃) ≠ ⊤) (congrArg Subrepresentation.toSubmodule he)⟩⟩
  apply IsSimpleOrder.mk
  intro W
  by_cases hz : W.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective hz)
  right
  obtain ⟨v,hv,hv'⟩ := W.toSubmodule.ne_bot_iff.mp hz
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv' (funext h)
  have hw : (7*v i) • vec i ∈ W.toSubmodule := by
    rw [← one_line e]
    exact W.toSubmodule.sum_mem fun y _ => W.toSubmodule.smul_mem _
      (W.apply_mem_toSubmodule _ hv)
  have hne : 7*v i ≠ 0 := mul_ne_zero (by norm_num) hi
  have hvec : vec i ∈ W.toSubmodule := by
    simpa only [smul_smul,inv_mul_cancel₀ hne,one_smul] using W.toSubmodule.smul_mem (7*v i)⁻¹ hw
  apply Subrepresentation.toSubmodule_injective
  change W.toSubmodule = ⊤
  apply top_unique
  intro z _
  rw [← decomposition z]
  refine W.toSubmodule.sum_mem fun j _ => W.toSubmodule.smul_mem _ ?_
  rw [← shifted e i j]
  exact W.apply_mem_toSubmodule _ hvec

theorem first_axis (e : k) (i : I₃) :
    rep e ⟨1,0,0⟩ (vec i) = stdAddChar (3*(e*rot i)) • vec i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [rep_apply,phase]
  · simp [rep_apply,vec,h]

theorem no_intertwiner (f : Representation.IntertwiningMap (rep 1) (rep (-1))) (i : I₃) :
    f (vec i) = 0 := by
  have h := Representation.IntertwiningMap.isIntertwining _ _ f ⟨1,0,0⟩ (vec i)
  rw [first_axis,_root_.map_smul] at h
  funext j
  have h' := congrFun h j
  simp only [Pi.smul_apply,smul_eq_mul,rep_apply,phase,mul_zero,zero_add,
    add_zero,one_mul,mul_one,neg_mul,mul_neg] at h'
  by_contra hn
  exact rot_sign i j (injective_stdAddChar (mul_right_cancel₀ hn h'))

theorem cubic_distinct : IsEmpty (Representation.Equiv (rep 1) (rep (-1))) := by
  constructor
  intro e
  have h : e.toLinearEquiv (vec 0) = 0 := no_intertwiner e.toIntertwiningMap 0
  exact vec_ne_zero 0 (e.toLinearEquiv.injective (h.trans (map_zero _).symm))

end QV.Breaks
