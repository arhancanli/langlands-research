import TwistClass

noncomputable section
namespace QV.Twists

open Finset Filter
open scoped Topology ComplexConjugate

variable {G ι τ α : Type*} {l : Filter α}

theorem class_floor (s : Finset ι) (p : ℕ)
    (hp : 0 < p) (hs : 10*s.card ≤ p)
    (z : ℂ) (hz : ‖z‖=1) (hx : z.re ≤ -(1/2))
    (v t : α → Finset τ) (w : α → τ → ℝ) (u r b a : τ → ι → ℂ) (m : ℝ)
    (hv : ∀ c, t c ⊆ v c) (hw : ∀ c, ∀ x ∈ v c, 0 ≤ w c x)
    (ht : ∀ c, ∀ x ∈ t c, ∀ i ∈ s, (u x i)^p=1)
    (hn : ∀ c, ∀ x ∈ t c, ∀ i ∈ s, ‖u x i‖=1)
    (hd : ∀ c, ∀ x ∈ t c, Set.InjOn (u x) s)
    (ha : ∀ i ∈ s, ∀ x, ‖a x i‖=1)
    (hb : ∀ i ∈ s, ∀ x, a x i*conj (b x i)=b x i)
    (hm : 9/10 ≤ m)
    (hr : ∀ i ∈ s, Tendsto (fun c => energy (t c) (w c) (fun x => r x i)) l (𝓝 m))
    (htr : ∀ i ∈ s, Tendsto (fun c => energy (t c) (w c) (fun x => b x i)) l (𝓝 m))
    (he : ∀ i ∈ s, Tendsto (fun c =>
      avg (t c) (w c) (phaseTerm z (fun x => r x i) (fun x => a x i))) l (𝓝 0)) :
    ∀ᶠ c in l, (6/5:ℝ)*p*s.card ≤
      total s p u (fun x i => packet z (r x i) (b x i)) (w c) (v c) := by
  have h : ∀ᶠ c in l, ∀ i ∈ s,
      4/3 < energy (t c) (w c) (fun x => packet z (r x i) (b x i)) := by
    rw [eventually_all_finset]
    intro i hi
    exact packet_floor z t w _ _ _ (fun c x hxc => hw c x (hv c hxc))
      hz hx (ha i hi) (hb i hi) hm (hr i hi) (htr i hi) (he i hi)
  filter_upwards [h] with c hc
  exact class_bound s p u _ _ _ _ (hv c) (hw c) hp hs (ht c) (hn c) (hd c)
    (fun i hi => (hc i hi).le)

theorem coset_contradiction [l.NeBot] (s : Finset G) (ρ : G → ℝ)
    (k : G → ℕ) (d : G → α → ℝ) (p : ℕ)
    (hw : ∀ g ∈ s, 0 ≤ ρ g)
    (hfix : ∑ g ∈ s, ρ g * k g = 1)
    (hclass : ∀ g ∈ s, ∀ᶠ c in l, (6/5:ℝ)*p*k g ≤ d g c)
    (hunit : Tendsto (fun c => ∑ g ∈ s, ρ g * d g c) l (𝓝 ((p:ℝ)-1))) : False := by
  have he : ∀ᶠ c in l, 6/5*(p:ℝ) ≤ ∑ g ∈ s, ρ g * d g c := by
    have hall := (eventually_all_finset s).2 hclass
    filter_upwards [hall] with c hc
    calc
      6/5*(p:ℝ) = 6/5*p*(∑ g ∈ s, ρ g * k g) := by rw [hfix,mul_one]
      _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro g hg
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hc g hg) (hw g hg)
  have h := ge_of_tendsto hunit he
  linarith [Nat.cast_nonneg (α:=ℝ) p]

end QV.Twists
