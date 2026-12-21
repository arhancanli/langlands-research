import NormBarrier
import NormFiber

/-! Integer powers of a large block. The exact expansion and the resulting
moment argument are independent of the arithmetic large sieve input. -/
noncomputable section
namespace QV.NormPower
open Real Finset QV.NormSieve QV.NormDetector QV.NormCount QV.NormChoice

theorem expansion {ι κ : Type*} [CommMonoid κ] [DecidableEq κ]
    (s : Finset ι) (p : ι → κ) (f : ι → ℂ) (a : κ →* ℂ) (k : ℕ) :
    (∑ i ∈ s, f i * a (p i))^k =
      ∑ j ∈ (Fintype.piFinset (fun _ : Fin k => s)).image
          (fun w => ∏ m, p (w m)),
        NormFiber.push (Fintype.piFinset (fun _ : Fin k => s))
          (fun w => ∏ m, p (w m)) (fun w => ∏ m, f (w m)) j * a j := by
  rw [NormFiber.regroup _ _ _ (fun i hi => mem_image_of_mem _ hi)]
  have hp := Finset.prod_univ_sum (fun _ : Fin k => s)
    (fun (_ : Fin k) i => f i * a (p i))
  simp only [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,← map_prod] at hp
  exact hp

variable {u L b s d x r y h l : ℝ}
def top (s h : ℝ) := max (2*s) h
def rate (B : ℝ → ℝ) (s h d : ℝ) :=
  max (B s - d*s) (B (top s h) - d*top s h)

theorem choose_power (hx : 0 < x) (hr : x ≤ r) (hs : 0 < s)
    (hy : r ≤ top s h) :
    ∃ k : ℕ, 0 < k ∧ k ≤ ⌈s/x⌉₊ ∧ s ≤ (k:ℝ)*r ∧ (k:ℝ)*r ≤ top s h := by
  have hp := hx.trans_le hr
  have hk : 0 < s/r := div_pos hs hp
  refine ⟨⌈s/r⌉₊,Nat.ceil_pos.mpr hk,Nat.ceil_mono (div_le_div_of_nonneg_left hs.le hx hr),
    (div_le_iff₀ hp).mp (Nat.le_ceil _),?_⟩
  rcases le_total r s with hl|hl
  · have hn := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hk.le) hp
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hn
    apply le_trans _ (le_max_left _ _)
    linarith only [hn,hl]
  · have hn : ⌈s/r⌉₊ ≤ 1 := Nat.ceil_le.mpr (by
      rw [Nat.cast_one,div_le_iff₀ hp,one_mul]; exact hl)
    have ho : ⌈s/r⌉₊ = 1 := le_antisymm hn (Nat.ceil_pos.mpr hk)
    rw [ho,Nat.cast_one,one_mul]
    exact hy

variable {κ : Type*} {t : Finset κ} {f : κ → ℂ} {B : ℝ → ℝ}

def Within (B : ℝ → ℝ) (s h d : ℝ) : Prop :=
    ∀ z, s ≤ z → z ≤ top s h → B z - d*z ≤ rate B s h d

theorem within_fixed (l s h d : ℝ) : Within (fixedCost l) s h d :=
  fun _ h1 h2 => convex h1 h2 (le_max_left _ _) (le_max_right _ _)

theorem within_plateau (b s h d : ℝ) : Within (fun z => max b z) s h d := by
  intro z hz hy
  unfold rate
  have hi := le_max_left (max b s - d*s) (max b (top s h)-d*top s h)
  have ho := le_max_right (max b s - d*s) (max b (top s h)-d*top s h)
  generalize max (max b s - d*s) (max b (top s h)-d*top s h) = R at hi ho ⊢
  simp only [← max_sub_sub_right,max_le_iff] at hi ho ⊢
  constructor
  · linarith only [between (R:=R) (a:= -d) (b:=b) hz hy
        (by linarith only [hi.1]) (by linarith only [ho.1])]
  · linarith only [between (R:=R) (a:= 1-d) (b:=0) hz hy
        (by linarith only [hi.2]) (by linarith only [ho.2])]

theorem powered_count (hu : 0 ≤ u) (hl : 0 ≤ L) (hx : 0 < x)
    (hr : x ≤ r) (hs : 0 < s) (hy : r ≤ top s h) (hb : Within B s h d)
    (ht : ∀ j ∈ t, exp (d*r*u-L) ≤ ‖f j‖ ^ 2)
    (hf : ∀ k : ℕ, 0 < k → k ≤ ⌈s/x⌉₊ →
      energy t (fun i => f i ^ k) ≤ exp (B (k*r)*u+L)) :
    (t.card:ℝ) ≤ exp (rate B s h d*u+(↑⌈s/x⌉₊+1)*L) := by
  obtain ⟨k,hk,hmax,h1,h2⟩ := choose_power hx hr hs hy
  have hd : ∀ j ∈ t, exp (k*(d*r*u-L)) ≤ ‖f j^k‖ ^ 2 := by
    intro j hj
    rw [Real.exp_nat_mul, norm_pow, ← pow_mul, mul_comm k, pow_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (ht j hj) k
  have hh := count_single hd (hf k hk hmax)
  apply le_trans ((le_div_iff₀ (exp_pos _)).mpr hh)
  rw [← Real.exp_sub,Real.exp_le_exp]
  have hc : (k:ℝ) ≤ ↑⌈s/x⌉₊ := by exact_mod_cast hmax
  linarith only [mul_le_mul_of_nonneg_right (hb _ h1 h2) hu,
    mul_le_mul_of_nonneg_right hc hl]

theorem sextic_gain : rate (fixedCost 6) (3/4) 1 (2/3) = 7/12 := by
  norm_num [rate,top,fixedCost,max_def]

theorem strict_gain :
    rate (fixedCost 6) (3/4) 1 (2/3) < flexible 6 1 (2/3) (5/7) (11/7) := by
  rw [sextic_gain,QV.NormBarrier.sextic_value]
  norm_num

end QV.NormPower
