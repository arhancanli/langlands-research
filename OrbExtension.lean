import OrbScalar
import OrbSubnormal
import Mathlib.GroupTheory.GroupAction.Basic

noncomputable section
namespace QV.OrbitClass

variable {T A : Type*} [Group T] [CommGroup A]

/-- A central extension defined by a normalized factor set. -/
@[ext] structure Cover (a : Factor T A) where
  z : A
  g : T

variable {a : Factor T A}

instance : Group (Cover a) where
  one := ⟨1,1⟩
  mul x y := ⟨x.z * y.z * a.c x.g y.g, x.g*y.g⟩
  inv x := ⟨(x.z * a.c (x.g⁻¹) x.g)⁻¹,x.g⁻¹⟩
  one_mul x := by
    ext
    · exact show 1 * x.z * a.c 1 x.g = x.z by rw [a.left,one_mul,mul_one]
    · exact one_mul _
  mul_one x := by
    ext
    · exact show x.z * 1 * a.c x.g 1 = x.z by rw [a.right,mul_one,mul_one]
    · exact mul_one _
  inv_mul_cancel x := by
    ext
    · change (x.z * a.c (x.g⁻¹) x.g)⁻¹ * x.z * a.c (x.g⁻¹) x.g = 1
      rw [mul_assoc,inv_mul_cancel]
    · exact inv_mul_cancel _
  mul_assoc x y u := by
    ext
    · change x.z * y.z * a.c x.g y.g * u.z * a.c (x.g*y.g) u.g =
        x.z * (y.z * u.z * a.c y.g u.g) * a.c x.g (y.g*u.g)
      calc
        _ = x.z * y.z * u.z * (a.c x.g y.g * a.c (x.g*y.g) u.g) := by ac_rfl
        _ = _ := by rw [a.assoc]; ac_rfl
    · exact mul_assoc _ _ _

instance [Finite A] [Finite T] : Finite (Cover a) :=
  Finite.of_injective (fun x => (x.z,x.g)) (by
    intro x y h
    exact Cover.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

def project (c : Factor T A) : Cover c →* T where
  toFun := Cover.g
  map_one' := rfl
  map_mul' _ _ := rfl

theorem project_surjective (c : Factor T A) : Function.Surjective (project c) :=
  fun g => ⟨⟨1,g⟩,rfl⟩

theorem project_central (c : Factor T A) : (project c).ker ≤ Subgroup.center (Cover c) := by
  rintro ⟨z,g⟩ (hg : g = (1 : T))
  subst g
  rw [Subgroup.mem_center_iff]
  intro x
  apply Cover.ext
  · change x.z * z * c.c x.g 1 = z * x.z * c.c 1 x.g
    rw [c.left,c.right,mul_comm x.z z]
  · exact (mul_one _).trans (one_mul _).symm

theorem cover_nilpotent [Group.IsNilpotent T] (c : Factor T A) :
    Group.IsNilpotent (Cover c) :=
  Subgroup.isNilpotent_of_ker_le_center (project c) (project_central c)

theorem all_cuts_in_cover [Finite A] [Finite T] [Group.IsNilpotent T]
    (c : Factor T A) (D : Subgroup (Cover c)) : D.IsSubnormal := by
  let _ := cover_nilpotent c
  exact nil_chain D

/-- Any subgroup over which a scalar central character can be induced
must contain the central kernel, as the monomial lines are preserved. -/
theorem kernel_in_line_stabilizer {Z : Type*} [MulAction (Cover a) Z]
    (x : Z) (h : ∀ z : A, (⟨z,1⟩ : Cover a) • x = x) :
    (project a).ker ≤ MulAction.stabilizer (Cover a) x := by
  rintro ⟨z,g⟩ (hg : g = (1 : T))
  subst g
  exact h z

end QV.OrbitClass
