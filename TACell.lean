import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Tactic.Group

/-! Exactness on the determinant fibre with a nontrivial central lattice.
P denotes rational points, C the lattice, and ker p the small group. -/
namespace QV.TypeA
variable {G D : Type*} [Group G] [CommGroup D] (p : G →* D)
    (P C : Subgroup G)

def same (x y : G) : Prop := ∃ a ∈ P, ∃ c ∈ C, y = a*x*c

theorem same_refl (x : G) : same P C x x :=
  ⟨1,P.one_mem,1,C.one_mem,by simp⟩

theorem same_symm {x y : G} (h : same P C x y) : same P C y x := by
  obtain ⟨a,ha,c,hc,rfl⟩ := h
  exact ⟨a⁻¹,P.inv_mem ha,c⁻¹,C.inv_mem hc,by group⟩

theorem same_trans {x y z : G} (h : same P C x y) (k : same P C y z) :
    same P C x z := by
  obtain ⟨a,ha,c,hc,rfl⟩ := h
  obtain ⟨b,hb,d,hd,rfl⟩ := k
  exact ⟨b*a,P.mul_mem hb ha,c*d,C.mul_mem hc hd,by group⟩

theorem same_down {x y : G} (h : same P C x y) :
    same (P.map p) (C.map p) (p x) (p y) := by
  obtain ⟨a,ha,c,hc,rfl⟩ := h
  exact ⟨p a,⟨a,ha,rfl⟩,p c,⟨c,hc,rfl⟩,by simp⟩

theorem fibre_exists (x : G) (t : G) :
    same (P.map p) (C.map p) (p t) (p x) ↔
      ∃ h ∈ p.ker, same P C (h*t) x := by
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨c,hc,rfl⟩,e⟩
    refine ⟨a⁻¹*x*c⁻¹*t⁻¹,?_,a,ha,c,hc,by group⟩
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_mul,map_inv,map_inv,map_inv,e]
    group
  · rintro ⟨h,hh,he⟩
    simpa only [map_mul,MonoidHom.mem_ker.mp hh,one_mul] using same_down p P C he

theorem fibre_injective (hd : ∀ u ∈ P.map p, u ∈ C.map p → u = 1)
    {x y : G} (hx : x ∈ p.ker) (hy : y ∈ p.ker) :
    same P C x y ↔ same (P ⊓ p.ker) (C ⊓ p.ker) x y := by
  constructor
  · rintro ⟨a,ha,c,hc,h⟩
    have he : p a * p c = 1 := by
      simpa only [map_mul,MonoidHom.mem_ker.mp hx,MonoidHom.mem_ker.mp hy,mul_one]
        using (congrArg p h).symm
    have ea : p a = 1 := hd _ ⟨a,ha,rfl⟩
      ⟨c⁻¹,C.inv_mem hc,by rw [map_inv,← eq_inv_of_mul_eq_one_left he]⟩
    have ec : p c = 1 := by simpa [ea] using he
    exact ⟨a,⟨ha,MonoidHom.mem_ker.mpr ea⟩,c,⟨hc,MonoidHom.mem_ker.mpr ec⟩,h⟩
  · rintro ⟨a,ha,c,hc,h⟩
    exact ⟨a,ha.1,c,hc.1,h⟩

end QV.TypeA
