import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Local equations for the central double cover and its two generators. -/
namespace QV.Quaternion
variable {K : Type*} [Field K]

theorem norm_product (a b c i f g : K) (hi : i^2= -1)
    (he : f^2-c^2*g^2 = a^2*b^2) :
    (a*b+i*c*g)*(a*b-i*c*g) = f^2 := by
  linear_combination -he - c^2*g^2*hi

theorem norm_factor (a f g : K) : (f+a*g)*(f-a*g) = f^2-a^2*g^2 := by ring

theorem nonsquare_of_involution (β : K ≃+* K) (i G : K) (hi : i^2= -1)
    (hfix : β i = i) (hs : β G = -G) (hh : ∀ x, β (β x)=x) (hg : G ≠ 0)
    (h2 : (2:K) ≠ 0) : ¬ ∃ z : K, z^2=G := by
  rintro ⟨z,hz⟩
  have h : (β z)^2=(i*z)^2 := by rw [← map_pow,hz,hs,mul_pow,hi,hz,neg_one_mul]
  have he : (β z - i*z)*(β z + i*z)=0 := by rw [mul_comm,← sq_sub_sq,h,sub_self]
  have hn : z = -z := by
    rcases mul_eq_zero.mp he with hx|hx
    · have hr := congrArg β (sub_eq_zero.mp hx)
      rw [hh,map_mul,hfix,sub_eq_zero.mp hx,← mul_assoc,← pow_two,hi,neg_one_mul] at hr
      exact hr
    · have hr := congrArg β (eq_neg_of_add_eq_zero_left hx)
      rw [hh,map_neg,map_mul,hfix,eq_neg_of_add_eq_zero_left hx,mul_neg,neg_neg,
        ← mul_assoc,← pow_two,hi,neg_one_mul] at hr
      exact hr
  have hz' : z=0 := (mul_eq_zero.mp (show 2*z=0 by rw [two_mul, ←sub_neg_eq_add, ←hn,sub_self])).resolve_left h2
  exact hg (hz.symm.trans (by simp [hz']))

theorem first_lift {i b F F' H k w : K} (hi : i^2= -1) (hF : F ≠ 0)
    (hn : F*F'=b^2) (hw : w^2=k*F*H) : (i*(b/F)*w)^2 = k*F'*(-H) := by
  rw [mul_pow,mul_pow,div_pow,hi,hw,← hn]
  field_simp

theorem second_lift {i F H k w : K} (hi : i^2= -1) (hw : w^2=k*F*H) :
    (i*w)^2=k*F*(-H) := by rw [mul_pow,hi,hw]; ring

theorem first_square (α : K ≃+* K) (i b F w : K)
    (hi : i^2= -1) (hai : α i=i) (hab : α b=b)
    (hn : F*α F=b^2) (hb : b ≠ 0) (hw : α w=i*(b/F)*w) :
    α (α w) = -w := by
  rw [hw,map_mul,map_mul,map_div₀,hai,hab,hw]
  have hf : F ≠ 0 := fun h => (pow_ne_zero 2 hb) (by rw [←hn,h,zero_mul])
  have hg : α F ≠ 0 := by simpa using hf
  field_simp
  linear_combination b^2*w*hi+w*hn

theorem second_square (β : K ≃+* K) (i w : K) (hi : i^2= -1)
    (hbi : β i=i) (hw : β w=i*w) :
    β (β w) = -w := by
  rw [hw,map_mul,hbi,hw,←mul_assoc,←pow_two,hi,neg_one_mul]

theorem anticommute (α β : K ≃+* K) (i b F w : K)
    (hai : α i=i) (hbi : β i=i) (hbb : β b= -b) (hbf : β F=F)
    (ha : α w=i*(b/F)*w) (hb : β w=i*w) :
    α (β w) = -β (α w) := by
  rw [hb,ha,map_mul,hai,map_mul,map_mul,map_div₀,hbi,hbb,hbf,hb,ha]
  ring

end QV.Quaternion
