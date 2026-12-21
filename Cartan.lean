import Valued

/-! A concrete rank-two Cartan decomposition by pivoting on an entry
of least valuation. The right and left factors absorb scalar matrices. -/
noncomputable section
open Matrix
open scoped MatrixGroups
namespace QV.BT
variable {F : Type*} [Field F]

def turn (F : Type*) [Field F] (i : I₂) : G₂ F := if i = 0 then sw F else 1

theorem turned (A : G₂ F) (i j : I₂) :
    (turn F i * A * turn F j).val 1 1 = A.val i j := by
  fin_cases i <;> fin_cases j <;>
    simp [turn, Units.val_mul, sw_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

namespace Discrete
variable (v : Discrete F)

theorem turn_zero (i : I₂) : v.disp (turn F i) = 0 := by
  unfold turn
  split <;> simp

theorem int_turn (i : I₂) : v.bounded (turn F i) 0 := by
  intro j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [turn, sw_val]

theorem ord_turn (i : I₂) : v.ord (det2 (turn F i)) = 0 := by
  fin_cases i <;> simp [turn, det2, sw_val, Matrix.det_fin_two]

theorem int_mul {A B : G₂ F} (ha : v.bounded A 0) (hb : v.bounded B 0) :
    v.bounded (A*B) 0 := by
  intro i j
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  exact v.badd (v.bmul (ha i 0) (hb 0 j)) (v.bmul (ha i 1) (hb 1 j))

theorem pivot (A : G₂ F) : ∃ s t : G₂ F, s ∈ v.K ∧ t ∈ v.K ∧
    v.bounded (s*A*t) 0 ∧ (s*A*t).val 1 1 = 1 ∧
    v.ord (det2 (s*A*t)) = v.disp A := by
  obtain ⟨u,hu,hdet,i,j,hij⟩ := v.normalize A
  refine ⟨turn F i * scale u, turn F j,
    v.K.mul_mem (v.turn_zero i) (v.disp_scale u), v.turn_zero j, ?_⟩
  rw [mul_assoc (turn F i) (scale u)]
  refine ⟨v.int_mul (v.int_mul (v.int_turn i) hu) (v.int_turn j),
    (turned _ i j).trans hij, ?_⟩
  rw [det_product, v.mul (det_ne _) (det_ne _), det_product, v.mul (det_ne _) (det_ne _),
    v.ord_turn, v.ord_turn, zero_add, add_zero, hdet]

/-- With bottom-right entry 1, two triangular matrices suffice. -/
theorem split_pivot (A : G₂ F) (n : ℕ) (ha : v.bounded A 0) (h11 : A.val 1 1 = 1)
    (hd : v.ord (det2 A) = n) :
    ∃ s t : G₂ F, s ∈ v.K ∧ t ∈ v.K ∧ A = s * v.D n * t := by
  let u := det2 A / v.π^n
  have hz : u ≠ 0 := div_ne_zero (det_ne A) (pow_ne_zero _ v.π_ne)
  have hu : v.ord u = 0 := by
    rw [show u = det2 A / v.π^n from rfl, v.ord_div (det_ne A) (pow_ne_zero _ v.π_ne),
      hd, v.ord_pow, sub_self]
  let s : G₂ F := GeneralLinearGroup.mkOfDetNeZero !![u,A.val 0 1;0,1]
    (by simp [Matrix.det_fin_two, hz])
  let t : G₂ F := GeneralLinearGroup.mkOfDetNeZero !![1,0;A.val 1 0,1]
    (by simp [Matrix.det_fin_two])
  have sv : s.val = !![u,A.val 0 1;0,1] := rfl
  have tv : t.val = !![1,0;A.val 1 0,1] := rfl
  refine ⟨s,t,?_,?_,?_⟩
  · apply v.integral_zero
    · intro i j
      rw [sv]
      fin_cases i <;> fin_cases j
      · exact Or.inr hu.ge
      · exact ha 0 1
      · exact v.b0 0
      · exact v.b1
    · simp [det2, sv, Matrix.det_fin_two, hu]
  · apply v.integral_zero
    · intro i j
      rw [tv]
      fin_cases i <;> fin_cases j
      · exact v.b1
      · exact v.b0 _
      · exact ha 1 0
      · exact v.b1
    · simp [det2, tv, Matrix.det_fin_two]
  · have h00 : u * v.π^n + A.val 0 1 * A.val 1 0 = A.val 0 0 := by
      dsimp only [u]
      rw [div_mul_cancel₀ _ (pow_ne_zero _ v.π_ne), det2, Matrix.det_fin_two, h11,
        mul_one, sub_add_cancel]
    apply GeneralLinearGroup.ext
    intro i j
    rw [Units.val_mul, Units.val_mul, sv, tv, v.D_val]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h11]

theorem cartan (A : G₂ F) : ∃ s t : G₂ F, s ∈ v.K ∧ t ∈ v.K ∧
    A = s * v.D (v.disp A) * t := by
  obtain ⟨s,t,hs,ht,hb,h11,hd⟩ := v.pivot A
  obtain ⟨x,y,hx,hy,e⟩ := v.split_pivot _ _ hb h11 hd
  refine ⟨s⁻¹*x,y*t⁻¹,v.K.mul_mem (v.K.inv_mem hs) hx,
    v.K.mul_mem hy (v.K.inv_mem ht), ?_⟩
  calc
    A = s⁻¹*(s*A*t)*t⁻¹ := by group
    _ = _ := by rw [e]; group

theorem double_coset (A B : G₂ F) : v.disp A = v.disp B ↔
    ∃ s t : G₂ F, s ∈ v.K ∧ t ∈ v.K ∧ A = s * B * t := by
  constructor
  · intro h
    obtain ⟨s,t,hs,ht,ea⟩ := v.cartan A
    obtain ⟨x,y,hx,hy,eb⟩ := v.cartan B
    rw [h] at ea
    refine ⟨s*x⁻¹,y⁻¹*t,v.K.mul_mem hs (v.K.inv_mem hx),
      v.K.mul_mem (v.K.inv_mem hy) ht, ?_⟩
    calc
      A = s * v.D (v.disp B) * t := ea
      _ = s*x⁻¹ * (x * v.D (v.disp B) * y) * (y⁻¹*t) := by group
      _ = _ := by rw [← eb]
  · rintro ⟨s,t,hs,ht,rfl⟩
    rw [v.right_zero _ ht, v.left_zero hs]

#print axioms QV.BT.Discrete.cartan
#print axioms QV.BT.Discrete.double_coset
end Discrete
end QV.BT
