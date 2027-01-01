import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.KrullDimension.Zero

noncomputable section
namespace QV.Equalize

open Ideal

variable {R : Type*} [CommRing R] {ι : Type*}

/-- A finite local covering expressed before pulling it back to the
global ring. No equality between characteristic-zero components is used. -/
theorem local_cover (Q P : Ideal R) (t : Finset ι) (C : ι → Ideal R)
    (cover : t.inf C ≤ Q.radical) (prime : P.IsPrime) (contains : Q ≤ P) :
    ∃ i ∈ t, C i ≤ P :=
  prime.inf_le'.mp (cover.trans (prime.radical_le_iff.mpr contains))

theorem cover_along {A : Type*} [CommRing A] (f : A →+* R)
    (Q : Ideal A) (P : Ideal R) (t : Finset ι) (C : ι → Ideal A)
    (cover : t.inf C ≤ Q.radical) (prime : P.IsPrime) (contains : Q.map f ≤ P) :
    ∃ i ∈ t, (C i).map f ≤ P := by
  obtain ⟨i, hi, h⟩ := local_cover Q (P.comap f) t C cover
    (Ideal.IsPrime.comap f) (Ideal.map_le_iff_le_comap.mp contains)
  exact ⟨i, hi, Ideal.map_le_iff_le_comap.mpr h⟩

/-- The chosen index at each place can depend on the global prime. -/
theorem choose_components {V : Type*} {A : V → Type*} [∀ v, CommRing (A v)]
    (f : ∀ v, A v →+* R) (Q : ∀ v, Ideal (A v)) (P : Ideal R)
    (t : V → Finset ι) (C : ∀ v, ι → Ideal (A v))
    (cover : ∀ v, (t v).inf (C v) ≤ (Q v).radical) (prime : P.IsPrime)
    (contains : ∀ v, (Q v).map (f v) ≤ P) :
    ∃ a : V → ι, (∀ v, a v ∈ t v) ∧ ∀ v, (C v (a v)).map (f v) ≤ P := by
  choose a ha h using fun v =>
    cover_along (f v) (Q v) P (t v) (C v) (cover v) prime (contains v)
  exact ⟨a, ha, h⟩

theorem global_special_fibre [IsNoetherianRing R]
    {V : Type*} {A : V → Type*} [∀ v, CommRing (A v)]
    (f : ∀ v, A v →+* R) (Q : ∀ v, Ideal (A v))
    (t : V → Finset ι) (C : ∀ v, ι → Ideal (A v))
    (cover : ∀ v, (t v).inf (C v) ≤ (Q v).radical)
    (J B : Ideal R) (replace : (V → ι) → Ideal R)
    (contains : ∀ v, (Q v).map (f v) ≤ J) (away : B ≤ J)
    (move : ∀ a, (∀ v, a v ∈ t v) → replace a ≤ B.radical)
    (finite : ∀ a, (∀ v, a v ∈ t v) → ∀ P : Ideal R, P.IsPrime →
      replace a ≤ P → (∀ v, (C v (a v)).map (f v) ≤ P) → P.IsMaximal) :
    IsArtinianRing (R ⧸ J) := by
  let : IsNoetherianRing (R ⧸ J) :=
    isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  rw [isArtinianRing_iff_krullDimLE_zero,
    Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal]
  intro P hp
  have prime : P.IsPrime := hp.1.1
  have below : J ≤ P := hp.1.2
  obtain ⟨a, ha, pick⟩ := choose_components f Q P t C cover prime
    (fun v => (contains v).trans below)
  exact finite a ha P prime
    ((move a ha).trans (prime.radical_le_iff.mpr (away.trans below))) pick

end QV.Equalize
