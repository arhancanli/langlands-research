import ExchangeLift
import ExchangeJoint

namespace QV.Exchange
variable {A S H P : Type*} [Group A] [Group S] [Group H] [Group P]

def productMap (a : A →* H) (b : S →* H)
    (h : ∀ x y, Commute (a x) (b y)) : A × S →* H where
  toFun z := a z.1 * b z.2
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    exact (h y.1 x.2).mul_mul_mul_comm _ _

theorem factor_kernel (a : A →* H) (b : S →* H) (p : S →* P)
    (h : ∀ x y, Commute (a x) (b y)) (hker : b.ker ≤ p.ker)
    (hp : Function.Surjective p) (hc : ∀ z : P, (∀ y, Commute z y) → z = 1) :
    (productMap a b h).ker ≤ (p.comp (MonoidHom.snd A S)).ker := by
  rintro ⟨x,s⟩ he
  change a x * b s = 1 at he
  have hs : b s = (a x)⁻¹ := eq_inv_of_mul_eq_one_right he
  change p s = 1
  apply hc
  intro t
  obtain ⟨u,rfl⟩ := hp t
  have ht : b (s*u) = b (u*s) := by
    rw [map_mul, map_mul, hs]
    exact (h x u).inv_left.eq
  have hk : (s*u)⁻¹ * (u*s) ∈ b.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    exact ht
  have hm := MonoidHom.mem_ker.mp (hker hk)
  rw [map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul] at hm
  exact hm

theorem factor_exists (a : A →* H) (b : S →* H) (p : S →* P)
    (h : ∀ x y, Commute (a x) (b y)) (hker : b.ker ≤ p.ker)
    (hp : Function.Surjective p) (hc : ∀ z : P, (∀ y, Commute z y) → z = 1)
    (hs : Function.Surjective (productMap a b h)) :
    ∃ d : H →* P, (∀ x s, d (a x * b s) = p s) ∧ Function.Surjective d := by
  let v := p.comp (MonoidHom.snd A S)
  let m := productMap a b h
  have hk := factor_kernel a b p h hker hp hc
  let d := m.liftOfSurjective hs ⟨v,hk⟩
  have e : ∀ x s, d (a x * b s) = p s := by
    intro x s
    exact m.liftOfRightInverse_comp_apply (Function.surjInv hs)
      (Function.rightInverse_surjInv hs) ⟨v,hk⟩ (x,s)
  refine ⟨d,e,?_⟩
  intro y
  obtain ⟨s,rfl⟩ := hp y
  exact ⟨a 1 * b s, e 1 s⟩

theorem factor_central (a : A →* H) (b : S →* H) (p : S →* P)
    (h : ∀ x y, Commute (a x) (b y)) (hz : ∀ z ∈ p.ker, ∀ s, Commute z s)
    (hs : Function.Surjective (productMap a b h))
    (d : H →* P) (e : ∀ x s, d (a x * b s) = p s) :
    ∀ x ∈ d.ker, ∀ s, Commute x (b s) := by
  intro x hx s
  obtain ⟨⟨u,t⟩,rfl⟩ := hs x
  have ht : t ∈ p.ker := MonoidHom.mem_ker.mpr
    ((e u t).symm.trans (MonoidHom.mem_ker.mp hx))
  exact (h u s).mul_left ((hz t ht s).map b)

theorem centralizer (a : A →* H) (b : S →* H) (z : H) :
    (∀ x y, Commute z (a x * b y)) ↔
      (∀ x, Commute z (a x)) ∧ (∀ y, Commute z (b y)) := by
  refine ⟨fun h => ⟨fun x => ?_,fun y => ?_⟩,fun h x y =>
    (h.1 x).mul_right (h.2 y)⟩
  · simpa using h x 1
  · simpa using h 1 y

end QV.Exchange
