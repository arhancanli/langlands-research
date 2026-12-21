import Kernel
import Qp

/-! The normalized Satake formula as a finite integral over right cosets. -/
noncomputable section
open Module Polynomial Finset
open scoped Classical
namespace QV.BT.Discrete
variable {F E : Type*} [Field F] [Field E] (v : Discrete F)

def wave (w : E) (x : v.Vertex) := w ^ v.height x
@[simp] theorem wave_root (w : E) : v.wave w v.root = 1 := by simp [wave]
theorem wave_upper {A : G₂ F} (ha : Upper A) {w : E} (hw : w ≠ 0) (x : v.Vertex) :
    v.wave w (A • x) = w ^ v.ht A * v.wave w x := by
  rw [wave,v.height_translate ha,zpow_add₀ hw,wave]

namespace Digits
variable {v} {ι : Type*} [Zero ι] [Fintype ι] (R : v.Digits ι)

theorem root_sum (f : v.Vertex → E) :
    R.geometry.T E 1 f v.root = ∑ i : Option ι, f (R.ray i) := by
  have eq : R.sphere v.root 1 = univ.image R.ray := by
    ext y
    rw [R.mem_sphere,mem_image]
    constructor
    · intro h
      obtain ⟨i,hi⟩ := R.covers _ h
      exact ⟨i,mem_univ _,hi⟩
    · rintro ⟨i,_,rfl⟩
      exact R.radius _
  change (∑ y ∈ R.sphere v.root 1, f y) = _
  rw [eq, sum_image R.injective.injOn]

theorem root_value (w : E) :
    R.geometry.T E 1 (v.wave w) v.root = w⁻¹ + (Fintype.card ι : E) * w := by
  rw [R.root_sum,Fintype.sum_option]
  simp [ray,wave,nsmul_eq_mul]

theorem wave_eigen (T : R.H E) {w : E} (hw : w ≠ 0) :
    T.val (v.wave w) = T.val (v.wave w) v.root • v.wave w := by
  funext x
  obtain ⟨A,ha,rfl⟩ := v.upper_exists x
  rw [← v.act_root, ← (R.coords T).2 A, Pi.smul_apply, smul_eq_mul]
  have e : (fun y => v.wave w (A • y)) = w ^ v.ht A • v.wave w :=
    funext (v.wave_upper ha hw)
  rw [e, map_smul, Pi.smul_apply, smul_eq_mul, v.wave_upper ha hw,
    v.wave_root, mul_one, mul_comm]

theorem eigenvalue {w : E} (hw : w ≠ 0) :
    R.geometry.T E 1 (v.wave w) = (w⁻¹ + (Fintype.card ι : E) * w) • v.wave w := by
  rw [← R.root_value]
  exact R.wave_eigen (R.geometry.sphere E 1) hw

variable [CharZero E] [Infinite E] [IsAlgClosed E] (a : E)
  (ha : a^2 = (Fintype.card ι : E))

omit [Infinite E] [IsAlgClosed E] in
include ha in
theorem normalized (z : Eˣ) :
    R.geometry.T E 1 (v.wave ((z:E)/a)) =
      QV.Dual.atUnit z (QV.Dual.trace a) • v.wave ((z:E)/a) := by
  have hn := QV.Tree.Geometry.scale_ne Fintype.card_pos a ha
  rw [R.eigenvalue (div_ne_zero z.ne_zero hn), QV.Dual.at_trace, ← ha]
  congr 1
  rw [inv_div]
  field_simp
  ring

/-- Every kernel is integrated against the unramified normalized character.
The only Haar convention used is volume one for the vertex stabilizer. -/
theorem satake_integral (T : R.H E) (z : Eˣ) :
    QV.Dual.atUnit z (R.geometry.satake Fintype.card_pos a ha T).val =
      ∑ᶠ y, R.kernel T y * ((z:E)/a) ^ (v.height y) := by
  change _ = ∑ᶠ y, R.kernel T y * v.wave ((z:E)/a) y
  rw [← R.apply_root]
  obtain ⟨p,rfl⟩ := (R.geometry.presentation (K := E) Fintype.card_pos).surjective T
  have e : (R.geometry.satake Fintype.card_pos a ha
      (R.geometry.presentation Fintype.card_pos p)).val =
      aeval (QV.Dual.trace a) p := by
    unfold QV.Tree.Geometry.satake
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    rfl
  rw [e, ← aeval_algHom_apply]
  change aeval (QV.Dual.atUnit z (QV.Dual.trace a)) p =
    aeval (R.geometry.T E 1) p (v.wave ((z:E)/a)) v.root
  rw [End.aeval_apply_of_mem_apply_eq_smul (R.normalized a ha z), Pi.smul_apply,
    smul_eq_mul, v.wave_root, mul_one, coe_aeval_eq_eval]

end Digits
end QV.BT.Discrete

namespace QV.BT.Qp
variable (p : ℕ) [hp : Fact p.Prime]

theorem satake_sum (a : ℂ) (ha : a^2 = (p : ℂ)) (T : spherical p) (z : ℂˣ) :
    QV.Dual.atUnit z (satake p a ha T).val =
    ∑ᶠ y, (digits p).kernel T y * ((z:ℂ)/a) ^ ((data p).height y) :=
  (digits p).satake_integral a (by rw [ZMod.card,ha]) T z

theorem pgl_characterization (T : Module.End ℂ ((data p).Vertex → ℂ)) :
    T ∈ spherical p ↔ QV.Tree.Geometry.FiniteRows T ∧
    QV.Tree.Geometry.Commutes (Set.range (data p).project) T :=
  (digits p).projective_iff T

#print axioms QV.BT.Qp.satake_sum
#print axioms QV.BT.Qp.pgl_characterization
end QV.BT.Qp
