import CubicTwist
import CubicAverage

noncomputable section
namespace QV.Cubic

open Finset Function

variable {X : Type*} [Fintype X] [DecidableEq X] [CommGroup X]

theorem fixed_sum (r y : X) (hy : reflect r y = y) (a : X → ℤ) :
    ∑ t ∈ univ.filter (fun t => reflect r t=t), a t =
      ∑ s ∈ univ.filter (fun s => s^2=1), a (y*s) := by
  symm
  refine sum_bij (fun s _ => y*s) ?_ ?_ ?_ ?_
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _,(fixed_fiber r y hy _).mpr ⟨s,(mem_filter.mp hs).2,rfl⟩⟩
  · intro s _ s' _ he
    exact mul_left_cancel he
  · intro t ht
    obtain ⟨s,hs,he⟩ := (fixed_fiber r y hy t).mp (mem_filter.mp ht).2
    exact ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩,he.symm⟩
  · intro s _
    rfl

theorem fixed_lower (r : X) (a : X → ℤ)
    (h : ∀ y, r*y^2=1 → -1 ≤ ∑ s ∈ univ.filter (fun s => s^2=1), a (y*s)) :
    -1 ≤ ∑ t ∈ univ.filter (fun t => reflect r t=t), a t := by
  by_cases hc : ∃ y, reflect r y=y
  · obtain ⟨y,hy⟩ := hc
    rw [fixed_sum r y hy a]
    exact h _ ((fixed_character _ _).mp hy)
  have he : univ.filter (fun t => reflect r t=t) = ∅ := by
    ext i
    simp [show reflect r i ≠ i from fun hg => hc ⟨i,hg⟩]
  simp [he]

theorem cyclic_orders (r : X) (a : X → ℤ)
    (dual : ∀ i, a ((r*i)⁻¹) = a i)
    (nonzero : ∀ i, r*i^2≠1 → 0 ≤ a i)
    (regular : ∀ i, r*i^2=1 → a i ≤ 0)
    (top : ∑ i, a i ≤ 0)
    (field : ∀ y, r*y^2=1 → -1 ≤ ∑ s ∈ univ.filter (fun s => s^2=1), a (y*s)) :
    Orders (reflect r) a :=
  ⟨double_reflect r,dual,fun i h => nonzero i ((nonfixed_iff _ _).mp h),
    fun i h => regular i ((fixed_character _ _).mp h),top,fixed_lower r a field⟩

theorem cubic_obstruction {G : Type*} [Fintype G]
    (Y : G → Type*) [∀ g, Fintype (Y g)] [∀ g, DecidableEq (Y g)]
    (σ : ∀ g, Y g → Y g) (a : ∀ g, Y g → ℤ) (χ : ∀ g, Y g → ℂ)
    (hs : ∀ g, Orders (σ g) (a g)) (hu : ∀ g i, ‖χ g i‖=1)
    (one : G) (h1 : ∀ i, χ one i=1)
    (p q d : ℤ) (hp : p=1) (hq : q=0 ∨ q=1) (hd : d=p+q)
    (hl : (∑ g, ∑ i, χ g i * (a g i : ℂ)) = (Fintype.card G : ℂ)*d) : False := by
  have := descent_order Y σ a χ hs hu one h1 d hl
  omega

end QV.Cubic
