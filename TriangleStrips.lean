import TriangleCoins

noncomputable section
namespace QV.Triangle

/-! If b = q*a + r, the possible column lengths modulo a
below b or b+a are the neighbouring counts tested below. -/

def allowed (m q r : ℕ) : Prop :=
  packs (m+1) (q+1) ∨ (r = 0 ∧ packs (m+1) q)

def strip (m q r : ℕ) : Prop :=
  packs (m+1) q ∧ (r ≠ 0 → packs (m+1) (q+1))

theorem criterion (m q r : ℕ) :
    allowed m q r ↔ strip m q r ∨ strip m (q+1) r := by
  constructor
  · rintro (h|⟨h,hq⟩)
    · rcases adjacent _ _ h with ⟨u,v⟩|⟨u,v⟩
      · exact Or.inl ⟨u,fun _ => v⟩
      · exact Or.inr ⟨u,fun _ => v⟩
    · exact Or.inl ⟨hq,fun e => (e h).elim⟩
  · rintro (⟨h,f⟩|⟨h,_⟩)
    · by_cases hr : r = 0
      · exact Or.inr ⟨hr,h⟩
      · exact Or.inl (f hr)
    · exact Or.inl h

theorem short_count (a q r u : ℕ) (ha : u < a) (lo : r ≤ u) (hq : 0 < q) :
    u+(q-1)*a < q*a+r ∧ q*a+r ≤ u+q*a := by
  have : (q-1)*a + a = q*a := by rw [← Nat.succ_mul, show (q-1).succ = q by omega]
  omega

theorem long_count (a q r u : ℕ) (ha : r < a) (lo : u < r) :
    u+q*a < q*a+r ∧ q*a+r ≤ u+(q+1)*a := by rw [Nat.succ_mul]; omega

theorem quotient_step (a b : ℕ) (ha : 0 < a) :
    (b+a)/a = b/a+1 ∧ (b+a)%a = b%a := by
  exact ⟨Nat.add_div_right b ha, Nat.add_mod_right b a⟩

theorem large_ratio (m q r : ℕ) (h : m*(m+1) ≤ q+1) : allowed m q r :=
  Or.inl (threshold (m+1) _ (by omega) h)

theorem positive_width (k x : ℕ) (hx : 0 < x) (h : packs k x) : k ≤ x := by
  obtain ⟨s,t,ht,rfl⟩ := h
  cases s with
  | zero => simp at ht; simp [ht] at hx
  | succ s => rw [Nat.succ_mul];omega

theorem regular_range (m q r : ℕ) (hq : 0 < q) (h : allowed m q r) :
    m ≤ q := by
  rcases h with h|⟨_,h⟩
  · have := positive_width _ _ (Nat.succ_pos q) h
    omega
  · have := positive_width _ _ hq h
    omega

end QV.Triangle
