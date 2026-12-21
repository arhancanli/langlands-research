import MeshUnit

/-! An exact average for a common frequency. The values may lie in an
arbitrary complex vector space. No norm or asymptotic argument is used. -/
noncomputable section
open Finset AddChar
open scoped Classical
namespace QV.Mesh
variable {R V : Type*} [CommRing R] [AddCommGroup V]

theorem same_ideal [IsLocalRing R] {x y : R} (hx : x ≠ 0) (h : x ∣ y) (k : y ∣ x) :
    Associated x y := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,hb⟩ := k
  have hu : IsUnit (a*b) := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (a*b) with hh|hh
    · exact hh
    · have hz : x * (1 - a*b) = 0 := by
        rw [mul_sub,mul_one, ← mul_assoc, sub_eq_zero]
        exact hb
      exact (hx (hh.mul_left_eq_zero.mp hz)).elim
  exact associated_mul_unit_right _ _ (isUnit_of_mul_isUnit_left hu)

variable [Fintype Rˣ]
def orbit (Y : R → V) (x : R) := ∑ u : Rˣ, Y (x*u.val)

theorem orbit_assoc (Y : R → V) {x y : R} (h : Associated x y) :
    orbit Y x = orbit Y y := by
  obtain ⟨u,rfl⟩ := h
  symm
  simp only [orbit,mul_assoc]
  exact Equiv.sum_comp (Equiv.mulLeft u) (fun v => Y (x*v.val))

def corrected (Y : R → V) (δ x : R) := if x = 0 then orbit Y δ else orbit Y x

theorem corrected_eq [IsLocalRing R] {δ : R} (hd : δ ≠ 0)
    (h : ∀ z : R, z ≠ 0 → z ∣ δ) (Y : R → V) (x : R) :
    corrected Y δ (x+δ) = corrected Y δ x := by
  by_cases hx : x = 0
  · simp [corrected,hx,hd]
  by_cases hy : x+δ = 0
  · rw [corrected,corrected,ite_eq_left hy,ite_eq_right hx]
    rw [eq_neg_of_add_eq_zero_left hy]
    exact orbit_assoc Y ⟨-1,by simp⟩
  rw [corrected,corrected,ite_eq_right hy,ite_eq_right hx]
  have hd1 : x ∣ x+δ := dvd_add (dvd_refl _) (h x hx)
  have hd2 := dvd_sub (dvd_refl (x+δ)) (h (x+δ) hy)
  rw [add_sub_cancel_right] at hd2
  exact orbit_assoc Y (same_ideal hy hd2 hd1)

variable [Fintype R] [Module ℂ V]

omit [Fintype Rˣ] in
theorem cancel_shift {δ : R} (χ : AddChar R ℂ) (he : χ δ ≠ 1)
    (Y : R → V) (h : ∀ x, Y (x+δ)=Y x) : (∑ x, χ x • Y x) = 0 := by
  have hh := Equiv.sum_comp (Equiv.addRight δ) (fun x => χ x • Y x)
  change (∑ x, χ (x+δ) • Y (x+δ)) = ∑ x, χ x • Y x at hh
  simp only [h,map_add_eq_mul,mul_comm _ (χ δ),
    mul_smul, ← smul_sum] at hh
  exact (smul_eq_zero.mp (show (χ δ - 1) • (∑ x, χ x • Y x) = 0 by
    rw [sub_smul,one_smul,hh,sub_self])).resolve_left (sub_ne_zero.mpr he)

theorem shell [IsLocalRing R] {δ : R} (hd : δ ≠ 0)
    (h : ∀ z : R, z ≠ 0 → z ∣ δ) (χ : AddChar R ℂ) (he : χ δ ≠ 1)
    (Y : R → V) : (∑ x, χ x • orbit Y x) = orbit Y 0 - orbit Y δ := by
  have hz := cancel_shift χ he _ (corrected_eq hd h Y)
  rw [← sub_zero (∑ x, χ x • orbit Y x), ← hz, ← sum_sub_distrib]
  rw [sum_eq_single 0]
  · simp [corrected]
  · intro x _ hx
    simp [corrected,hx]
  · simp

def plane (χ : AddChar R ℂ) (f : R → R) (Y : R → V) (u : Rˣ) :=
  ∑ y, ∑ x, χ (x-y) • Y ((f x-f y)*u.val)

theorem average [IsLocalRing R] {δ : R} (hd : δ ≠ 0)
    (h : ∀ z : R, z ≠ 0 → z ∣ δ) (χ : AddChar R ℂ) (he : χ δ ≠ 1)
    (f : R → R) (hf : ∀ x y, Associated (f x - f y) (x-y)) (Y : R → V) :
    ∑ u, plane χ f Y u = Fintype.card R • (orbit Y 0 - orbit Y δ) := by
  unfold plane
  rw [sum_comm,← card_univ, ← sum_const]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  simp only [← smul_sum]
  rw [← shell hd h χ he]
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => ?_
  exact congrArg (fun v => χ (x-y) • v) (orbit_assoc Y (hf x y))

end QV.Mesh
