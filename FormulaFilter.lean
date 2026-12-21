import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Nat.Init

/-! Top-degree comparison without a spectral-sequence library.
A finite descending filtration on a four-term complex suffices.
gradedExact states exactness in the indicated degree of the associated graded. -/
namespace QV.Formula.Filter
variable {R A B C D : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

def gradedExact (p : A →ₗ[R] B) (q : B →ₗ[R] C)
    (F : ℕ → Submodule R A) (G : ℕ → Submodule R B) (H : ℕ → Submodule R C)
    (i : ℕ) : Prop :=
  ∀ x ∈ G i, q x ∈ H (i+1) → ∃ a ∈ F i, x - p a ∈ G (i+1)

theorem tail_exact (p : A →ₗ[R] B) (q : B →ₗ[R] C)
    (F : ℕ → Submodule R A) (G : ℕ → Submodule R B) (H : ℕ → Submodule R C)
    (hp : ∀ x, q (p x) = 0) (hf : Antitone F) (k N : ℕ) (hk : k ≤ N)
    (bottom : G N = ⊥)
    (hex : ∀ i, k ≤ i → i < N → gradedExact p q F G H i)
    (x : B) (hx : x ∈ G k) (zero : q x = 0) :
    ∃ a ∈ F k, p a = x := by
  induction hk using Nat.decreasingInduction generalizing x with
  | self =>
    rw [bottom] at hx
    exact ⟨0,(F _).zero_mem,(map_zero p).trans (show x = 0 from hx).symm⟩
  | of_succ i hi ih =>
    obtain ⟨a,ha,hx'⟩ := hex i le_rfl hi x hx (by rw [zero]; exact (H _).zero_mem)
    obtain ⟨b,hb,hpb⟩ := ih (fun j h => hex j (by omega)) _ hx' (by rw [map_sub,hp,zero,sub_zero])
    refine ⟨b+a,(F i).add_mem (hf (Nat.le_succ _) hb) ha,?_⟩
    rw [map_add,hpb,sub_add_cancel]

/-- The only possible obstruction is the first differential: if it vanishes we
can correct a representative in F^1 to make it an actual cocycle. -/
theorem lift_iff (q : B →ₗ[R] C) (r : C →ₗ[R] D)
    (G : ℕ → Submodule R B) (H : ℕ → Submodule R C) (K : ℕ → Submodule R D)
    (hq : ∀ x, r (q x) = 0) (hg : Antitone G) (N : ℕ) (hn : 2 ≤ N)
    (bottom : H N = ⊥)
    (hex : ∀ i, 2 ≤ i → i < N → gradedExact q r G H K i)
    (x : B) :
    (∃ y : B, x - y ∈ G 1 ∧ q y = 0) ↔ (∃ z ∈ G 1, q x - q z ∈ H 2) := by
  constructor
  · rintro ⟨y,hy,hy'⟩
    exact ⟨_,hy,by rw [map_sub,hy',sub_zero,sub_self]; exact (H _).zero_mem⟩
  · rintro ⟨z,hz,h⟩
    obtain ⟨b,hb,hpb⟩ := tail_exact q r G H K hq hg 2 N hn bottom hex _ h
      (by rw [map_sub,hq,hq,sub_zero])
    exact ⟨x-(z+b),by rw [sub_sub_cancel]; exact (G 1).add_mem hz (hg (by decide : 1 ≤ 2) hb),
      by rw [map_sub,map_add,hpb,add_sub_cancel,sub_self]⟩

/-- Two actual cocycles represent the same class exactly when their first
filtration classes agree modulo leading boundaries. -/
theorem detect (p : A →ₗ[R] B) (q : B →ₗ[R] C)
    (F : ℕ → Submodule R A) (G : ℕ → Submodule R B) (H : ℕ → Submodule R C)
    (hp : ∀ x, q (p x) = 0) (hf : Antitone F) (N : ℕ) (hn : 1 ≤ N)
    (bottom : G N = ⊥)
    (hex : ∀ i, 1 ≤ i → i < N → gradedExact p q F G H i)
    (x y : B) (hx : q x = 0) (hy : q y = 0) :
    (x-y ∈ p.range) ↔ ∃ a, x-y-p a ∈ G 1 := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,by rw [ha,sub_self];exact (G _).zero_mem⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,h⟩ := tail_exact p q F G H hp hf 1 N hn bottom hex _ ha
      (by rw [map_sub,map_sub,hp,hx,hy,sub_zero,sub_zero])
    exact ⟨b+a, by rw [map_add,h,sub_add_cancel]⟩

theorem degree_bound (a b c l m : ℕ)
    (weight : m+a = b+2*c+2*l) :
    (b:ℤ) + c + 2*l - m = (a:ℤ) - c := by omega

theorem bounded (a c t d : ℕ) (hc : c ≤ d) (h : (a:ℤ)-c+t ≤ 1) :
    a ≤ d+1 := by omega

end QV.Formula.Filter
