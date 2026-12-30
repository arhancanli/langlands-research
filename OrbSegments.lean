import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Range
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace QV.OrbitClass

/-- A block is parametrized by its left endpoint and one less than its length. -/
def points (v : ℝ × ℕ) : Multiset ℝ :=
  (Multiset.range (v.2+1)).map fun i => v.1 + ↑i

def narrow (v : ℝ × ℕ) : Prop := |2 * v.1 + (v.2 : ℝ)| < 1

theorem block_left (v : ℝ × ℕ) : v.1 ∈ points v :=
  Multiset.mem_map.mpr ⟨0, Multiset.mem_range.mpr (Nat.succ_pos _), by simp⟩

theorem block_right (v : ℝ × ℕ) : v.1 + (v.2 : ℝ) ∈ points v :=
  Multiset.mem_map.mpr ⟨v.2,Multiset.mem_range.mpr (Nat.lt_succ_self _),rfl⟩

theorem block_bounds {v : ℝ × ℕ} {x : ℝ} (h : x ∈ points v) :
    v.1 ≤ x ∧ x ≤ v.1 + (v.2 : ℝ) := by
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp h
  have hm := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_lt_succ (Multiset.mem_range.mp hi))
  exact ⟨le_add_of_nonneg_right (Nat.cast_nonneg _), add_le_add_right hm _⟩

/-- At a point of maximal absolute value the block size is forced by a floor. -/
theorem extreme_length {v : ℝ × ℕ} {x : ℝ} (hn : narrow v) (h : x ∈ points v)
    (hm : ∀ z ∈ points v, |z| ≤ |x|) :
    (v.2 : ℝ) ≤ 2*|x| ∧ 2*|x| < (v.2 : ℝ)+1 := by
  have b := block_bounds h
  have l := abs_le.mp (hm _ (block_left v))
  have r := abs_le.mp (hm _ (block_right v))
  have a := abs_lt.mp hn
  constructor
  · linarith
  · rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]; linarith
    · rw [abs_of_nonpos hx]; linarith

theorem extreme_start {v : ℝ × ℕ} {x : ℝ} (h : x ∈ points v)
    (hm : ∀ z ∈ points v, |z| ≤ |x|) :
    v.1 = if 0 ≤ x then x - (v.2 : ℝ) else x := by
  have b := block_bounds h
  split
  next hx =>
    have a := (abs_le.mp (hm _ (block_right v))).2
    rw [abs_of_nonneg hx] at a
    linarith
  next hx =>
    have a := (abs_le.mp (hm _ (block_left v))).1
    rw [abs_of_nonpos (le_of_not_ge hx)] at a
    linarith

theorem same_extreme_block {v w : ℝ × ℕ} {x : ℝ}
    (hv : narrow v) (hw : narrow w) (hx : x ∈ points v) (hy : x ∈ points w)
    (mv : ∀ z ∈ points v, |z| ≤ |x|) (mw : ∀ z ∈ points w, |z| ≤ |x|) : v = w := by
  have a := extreme_length hv hx mv
  have b := extreme_length hw hy mw
  have le {p q : ℕ} (e : (p : ℝ) < (q : ℝ)+1) : p ≤ q := by
    by_contra hn
    have t := (Nat.cast_le (α := ℝ)).mpr (show q+1 ≤ p by omega)
    push_cast at t
    exact (not_le.mpr e) t
  have eq : v.2 = w.2 := le_antisymm (le (a.1.trans_lt b.2)) (le (b.1.trans_lt a.2))
  exact Prod.ext (by rw [extreme_start hx mv,extreme_start hy mw,eq]) eq

theorem points_empty_iff (m : Multiset (ℝ × ℕ)) : m.bind points = 0 ↔ m = 0 := by
  constructor
  · intro e
    by_contra hm
    obtain ⟨v,hv⟩ := Multiset.exists_mem_of_ne_zero hm
    have h : v.1 ∈ m.bind points := Multiset.mem_bind.mpr ⟨v,hv,block_left v⟩
    rw [e] at h
    exact Multiset.notMem_zero _ h
  · rintro rfl
    simp

theorem recover_blocks (m n : Multiset (ℝ × ℕ)) (hm : ∀ v ∈ m, narrow v)
    (hn : ∀ v ∈ n, narrow v) (h : m.bind points = n.bind points) : m = n := by
  by_cases h0 : m.bind points = 0
  · exact ((points_empty_iff m).mp h0).trans ((points_empty_iff n).mp (h.symm.trans h0)).symm
  obtain ⟨x,hx,hmax⟩ := Multiset.exists_max_image (fun t : ℝ => |t|) h0
  obtain ⟨v,hv,ev⟩ := Multiset.mem_bind.mp hx
  obtain ⟨w,hw,ew⟩ := Multiset.mem_bind.mp (show x ∈ n.bind points by rwa [← h])
  have vw : v = w := same_extreme_block (hm v hv) (hn w hw) ev ew
    (fun _ y => hmax _ (Multiset.mem_bind.mpr ⟨_,hv,y⟩))
    (fun z y => hmax z (by rw [h]; exact Multiset.mem_bind.mpr ⟨_,hw,y⟩))
  subst w
  obtain ⟨u,hu⟩ := Multiset.exists_cons_of_mem hv
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hw
  have h' : u.bind points = t.bind points := by
    rw [hu,ht,Multiset.cons_bind,Multiset.cons_bind] at h
    exact add_left_cancel h
  have e := recover_blocks u t
    (fun z hz => hm z (by rw [hu]; exact Multiset.mem_cons_of_mem hz))
    (fun z hz => hn z (by rw [ht]; exact Multiset.mem_cons_of_mem hz)) h'
  rw [hu,ht,e]
termination_by m.card
decreasing_by rw [hu,Multiset.card_cons]; omega

end QV.OrbitClass
