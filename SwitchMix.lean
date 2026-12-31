import SwitchStrict
import Mathlib.Data.Finset.Max

noncomputable section
namespace QV.Switch

open Finset

/-- Allowed allocations of a rank between two blocks of size n. -/
def alloc (n d : ℕ) : Finset ℕ := (range (n+1)).filter (fun a => a ≤ d ∧ d-a ≤ n)

theorem alloc_mem (n d a : ℕ) : a ∈ alloc n d ↔ a ≤ n ∧ a ≤ d ∧ d-a ≤ n := by
  simp only [alloc, mem_filter, mem_range, Nat.lt_succ_iff]

theorem alloc_nonempty {n d : ℕ} (hd : d ≤ 2*n) : (alloc n d).Nonempty := by
  refine ⟨min d n, ?_⟩
  rw [alloc_mem]
  omega

/-- Min-plus convolution of the two cumulative Newton polygons. -/
def merged (A B : ℕ → ℚ) {n d : ℕ} (hd : d ≤ 2*n) : ℚ :=
  ((alloc n d).image fun a => A a + B (d-a)).min' ((alloc_nonempty hd).image _)

theorem merged_attained (A B : ℕ → ℚ) {n d : ℕ} (hd : d ≤ 2*n) :
    ∃ a ≤ n, ∃ b ≤ n, d = a+b ∧ merged A B hd = A a + B b := by
  have h : merged A B hd ∈ ((alloc n d).image fun a => A a + B (d-a)) :=
    min'_mem _ _
  obtain ⟨a, ha, he⟩ := mem_image.mp h
  rw [alloc_mem] at ha
  exact ⟨a,ha.1,d-a,ha.2.2,by omega,he.symm⟩

theorem merged_le (A B : ℕ → ℚ) {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (hd : a+b ≤ 2*n) : merged A B hd ≤ A a + B b := by
  apply min'_le
  apply mem_image.mpr
  refine ⟨a, (alloc_mem _ _ _).mpr (by omega), ?_⟩
  congr 2
  omega

variable {ι : Type} [Fintype ι] {n : ℕ} {f g : ι → ℕ → ℚ}
    {flip : ι → Prop} [DecidablePred flip]

theorem merged_strict (sep : separated f g n flip) {x y : ι}
    (hx : ¬flip x) (hy : flip y) {A B : ℕ → ℚ}
    (hA : lower f n A) (hB : lower g n B)
    {d : ℕ} (hp : 0 < d) (hu : d < 2*n) :
    ∑ i, chosen f g n flip i d < merged A B hu.le :=
  interior_strict sep hx hy hA hB hp hu (merged_attained A B hu.le)

theorem no_contact (sep : separated f g n flip) {x y : ι}
    (hx : ¬flip x) (hy : flip y) {A B : ℕ → ℚ}
    (hA : lower f n A) (hB : lower g n B)
    {d : ℕ} (hd : d ≤ 2*n)
    (e : ∑ i, chosen f g n flip i d = merged A B hd) :
    d = 0 ∨ d = 2*n := by
  by_contra he
  exact (merged_strict sep hx hy hA hB (d := d) (by omega) (by omega)).ne e

omit [Fintype ι] in
/-- Any sufficiently large opposite translation works at every label. -/
theorem translated_sep {w : ι → ℕ → ℚ} {t : ℚ}
    (h : ∀ i, ∀ a < n, ∀ b < n, w i a - w i b < t+t) :
    separated (fun i a => w i a + if flip i then t else -t)
              (fun i a => w i a + if flip i then -t else t) n flip := by
  intro i
  constructor <;> intro he a ha b hb <;> simp only [he, ↓reduceIte] <;>
    linarith [h i a ha b hb]

end QV.Switch
