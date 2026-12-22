import Mathlib.GroupTheory.Index

noncomputable section
namespace QV.Wild

variable {P D : Type*} [Group P] [Group D]

def allValues (P D : Type*) [Group P] [Group D] : P →* ((P →* D) → D) where
  toFun x f := f x
  map_one' := by ext f; exact map_one f
  map_mul' x y := by ext f; exact map_mul f x y

theorem universal_test {x : P} : x ∈ (allValues P D).ker ↔ ∀ f : P →* D, f x = 1 := by
  rw [MonoidHom.mem_ker]
  exact ⟨fun h f => congrFun h f, fun h => funext h⟩

theorem universal_stable (e : P →* P) {x : P} (hx : x ∈ (allValues P D).ker) :
    e x ∈ (allValues P D).ker :=
  universal_test.mpr fun f => universal_test.mp hx (f.comp e)

theorem universal_characteristic (P D : Type*) [Group P] [Group D] :
    (allValues P D).ker.Characteristic :=
  Subgroup.characteristic_iff_le_comap.mpr fun e _ hx => universal_stable e.toMonoidHom hx

theorem universal_commutation (f : P →* D)
    (ha : ∀ x ∈ f.ker, ∀ y ∈ f.ker, x*y = y*x)
    {x y : P} (hx : x ∈ (allValues P D).ker) (hy : y ∈ (allValues P D).ker) :
    x*y = y*x :=
  ha x (universal_test.mp hx f) y (universal_test.mp hy f)

theorem generator_injection {ι : Type*} {g : ι → P} (hg : Subgroup.closure (Set.range g) = ⊤) :
    Function.Injective (fun f : P →* D => fun i => f (g i)) := by
  intro f f' he
  apply MonoidHom.eq_of_eqOn_dense hg
  rintro _ ⟨i,rfl⟩
  exact congrFun he i

theorem universal_index [Finite D] {d : ℕ} {g : Fin d → P}
    (hg : Subgroup.closure (Set.range g) = ⊤) :
    (allValues P D).ker.index ≤ (Nat.card D)^(Nat.card D ^ d) := by
  let _ : Finite (P →* D) := Finite.of_injective _ (generator_injection hg)
  have hc : Nat.card (P →* D) ≤ Nat.card D ^ d := by
    simpa only [Nat.card_fun,Nat.card_fin] using
      Nat.card_le_card_of_injective _ (generator_injection (D := D) hg)
  rw [Subgroup.index_ker]
  refine le_trans (Nat.card_le_card_of_injective
    ((allValues P D).range.subtype) (Subgroup.subtype_injective _)) ?_
  rw [Nat.card_fun]
  exact Nat.pow_le_pow_right Nat.card_pos hc

end QV.Wild
