import AngleBound

noncomputable section
namespace QV.Angle

open Filter
open scoped Topology

variable {α ι : Type*} {l : Filter α}

theorem limiting_comparison (s : α → Finset ι) (w : α → ι → ℝ) (a b u : ι → ℂ)
    (hw : ∀ x, ∀ i ∈ s x, 0 ≤ w x i) (hu : ∀ i, ‖u i‖=1)
    (c r : ℝ) (hc : 0 ≤ c)
    (ha : Tendsto (fun x => mass (s x) (w x) a) l (𝓝 c))
    (hb : Tendsto (fun x => mass (s x) (w x) b) l (𝓝 c))
    (h0 : Tendsto (fun x => signed (s x) (w x) a u) l (𝓝 0))
    (hr : Tendsto (fun x => signed (s x) (w x) b u) l (𝓝 (c*r)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in l, dot (s x) (w x) a b < c*corr r+ε := by
  have hp := (((ha.const_mul 2).add (h0.const_mul 2)).mul
    ((hb.const_mul 2).add (hr.const_mul 2))).sqrt
  have hm := (((ha.const_mul 2).sub (h0.const_mul 2)).mul
    ((hb.const_mul 2).sub (hr.const_mul 2))).sqrt
  have he : (2*c+2*0)*(2*c+2*(c*r))=(2*c)*(2*c+2*(c*r)) := by ring
  have hf : (2*c-2*0)*(2*c-2*(c*r))=(2*c)*(2*c+2*(c*(-r))) := by ring
  have h := hp.add hm
  rw [he,hf,normalize_root c r hc,normalize_root c (-r) hc,← sub_eq_add_neg] at h
  have hh : 2*c*Real.sqrt (1+r)+2*c*Real.sqrt (1-r) < 4*(c*corr r+ε) := by
    unfold corr
    linarith
  filter_upwards [h.eventually (gt_mem_nhds hh)] with x ht
  have hlt := lt_of_le_of_lt (split_bound (s x) (w x) a b u (hw x) (fun i _ => hu i)) ht
  linarith

end QV.Angle
