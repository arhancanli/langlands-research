import MeshDetect
import MeshClosure
import EdgeDisc

/-! From tangent-disc estimates for the selected local vectors to accumulation
on the entire vertical line.  The estimates are analytic hypotheses. -/
noncomputable section
open Metric Set QV.Edge
namespace QV.Mesh

def boundaryData (x b : ℂ) : Prop :=
  ∃ (c A : ℝ), 0 < c ∧ ∀ B : ℝ, ∃ N R : ℝ, B < N ∧ 1 < N ∧ 0 < R ∧
    ∃ (z : ℂ) (f : ℂ → ℂ), ‖x-z‖ = R ∧ f x = b ∧
      DifferentiableOn ℂ f (closedBall z (far R N)) ∧
      (∀ y ∈ closedBall z (near R N), ‖f y‖ ≤ Real.exp (-c*N)) ∧
      (∀ y ∈ closedBall z (far R N), ‖f y‖ ≤ Real.exp (A*N^2))

theorem no_trace {x b : ℂ} (h : boundaryData x b) : b = 0 := by
  by_contra he
  obtain ⟨c,A,hc,h⟩ := h
  obtain ⟨N,R,hh,hn,hr,z,f,hx,hb,hd,hi,ho⟩ := h ((c+A-Real.log ‖b‖)/c)
  have bound := boundary hr hn hx hd hi ho
  rw [hb] at bound
  have hu := Real.log_le_log (norm_pos_iff.mpr he) bound
  rw [Real.log_exp] at hu
  have hh' := (div_lt_iff₀ hc).mp hh
  have hc' : c/N ≤ c := div_le_self hc.le hn.le
  linarith

variable {p E : ℕ} [hp : Fact p.Prime]

theorem int_unit (H : ℕ) (k : ℤ) (h : ¬(p:ℤ) ∣ k) :
    IsUnit (k : ZMod (p^(H+1))) := by
  rcases Int.eq_nat_or_neg k with ⟨n,rfl|rfl⟩
  · rw [Int.cast_natCast, ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (Nat.succ_pos H)]
    exact fun hd => h (Int.natCast_dvd_natCast.mpr hd)
  · rw [Int.cast_neg,Int.cast_natCast]
    apply IsUnit.neg
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (Nat.succ_pos H)]
    exact fun hd => h (dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hd))

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def comparison (V : Type*) [AddCommGroup V] [Module ℂ V]
    (p : ℕ) [Fact p.Prime] (E H : ℕ) (k : ℤ) (x : ℂ) : Prop :=
  ∃ (Y : ZMod (p^(H+1)) → V) (L : V →ₗ[ℂ] ℂ) (S : Set (ZMod (p^(H+1)))ˣ),
    (∀ v : (ZMod (p^(H+1)))ˣ, ∃ u ∈ S, (↑(E-1) : ZMod (p^(H+1))) ∣ v.val - u.val) ∧
    (∃ c a b z t : ℂ, c ≠ 0 ∧ t ≠ 0 ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ 1 < ‖(p:ℂ)*z‖ ∧
      L (orbit Y 0) = c*t ∧
      (a*b*p*z^2) * L (orbit Y ((p^H : ℕ) : ZMod (p^(H+1)))) =
        c * (1-p/((p:ℂ)-1)*QV.Transfer.euler a b z)*t) ∧
    ∀ u ∈ S, L (block k (coord E) Y u) ≠ 0 → ∃ b : ℂ, b ≠ 0 ∧ boundaryData x b

theorem no_comparison (ho : Odd p) (hE : 1 < E) (hd : p ∣ E-1) (hu : ¬p ∣ E)
    {H : ℕ} {k : ℤ} (hk : ¬ (p:ℤ) ∣ k) {x : ℂ} (h : comparison V p E H k x) :
    False := by
  obtain ⟨Y,L,S,hs,⟨c,a,b,z,t,hc,ht,ha,hb,hz,h0,hδ⟩,hbdy⟩ := h
  obtain ⟨u,hu',hu''⟩ := detects_local H ho hE hd hu (int_unit H k hk)
    Y L S hs hc ht ha hb hz h0 hδ
  obtain ⟨b',hb',ht'⟩ := hbdy u hu' hu''
  exact hb' (no_trace ht')

theorem accumulation (ho : Odd p) {α : ℂ} {Ω : ℝ} (hΩ : 0 < Ω) {S : Set ℂ}
    (h : ∀ H k, ¬(p:ℤ) ∣ k → translate α (step p H Ω k) ∉ closure S →
      ∃ E : ℕ, 1 < E ∧ p ∣ E-1 ∧ ¬p ∣ E ∧
        comparison V p E H k (translate α (step p H Ω k)))
    (w : ℂ) (hw : w.re = α.re) : w ∈ closure (S \ {w}) := by
  apply vertical_whole hp.out.one_lt hΩ _ w hw
  intro H k hk
  by_contra he
  obtain ⟨E,hE,hd,hu,hc⟩ := h H k hk he
  exact no_comparison ho hE hd hu hk hc

end QV.Mesh
