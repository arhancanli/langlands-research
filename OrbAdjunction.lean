import OrbInduction

noncomputable section
namespace QV.OrbitClass

open Trial
variable {G H V W k : Type*} [Group G] [Group H] [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

def HomSpace (p : G →* Module.End k V) (q : G →* Module.End k W) :
    Submodule k (V →ₗ[k] W) where
  carrier := {f | ∀ g v, f (p g v) = q g (f v)}
  zero_mem' := by intro g v; simp
  add_mem' := by intro f t hf ht g v; simp [hf g v,ht g v]
  smul_mem' := by intro a f hf g v; simp [hf g v]

variable (l : H →* G) (p : G →* Module.End k V) (q : H →* Module.End k W)

def atOne : HomSpace p (shift l q) →ₗ[k] HomSpace (p.comp l) q where
  toFun F := ⟨{
      toFun := fun v => (F.val v).val 1
      map_add' := by intro x y; rw [map_add]; rfl
      map_smul' := by intro c x; rw [map_smul]; rfl }, by
    intro h v
    change (F.val (p (l h) v)).val 1 = q h ((F.val v).val 1)
    rw [F.property (l h) v, identity_block]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def spread : HomSpace (p.comp l) q →ₗ[k] HomSpace p (shift l q) where
  toFun f := ⟨{
      toFun := fun v => ⟨fun g => f.val (p g v), by
        intro h g
        dsimp only
        rw [map_mul, Module.End.mul_apply]
        exact f.property h (p g v)⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        funext g
        change f.val (p g (v+w)) = f.val (p g v) + f.val (p g w)
        rw [map_add,map_add]
      map_smul' := by
        intro a v
        apply Subtype.ext
        funext g
        change f.val (p g (a • v)) = a • f.val (p g v)
        rw [map_smul,map_smul] }, by
    intro g v
    apply Subtype.ext
    funext x
    change f.val (p x (p g v)) = f.val (p (x*g) v)
    rw [map_mul,Module.End.mul_apply]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem atOne_spread (f : HomSpace (p.comp l) q) :
    atOne l p q (spread l p q f) = f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change f.val (p 1 v) = f.val v
  rw [map_one]
  rfl

theorem spread_atOne (F : HomSpace p (shift l q)) :
    spread l p q (atOne l p q F) = F := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext g
  change (F.val (p g v)).val 1 = (F.val v).val g
  rw [F.property g v, shift_apply, one_mul]

def reciprocity : HomSpace p (shift l q) ≃ₗ[k] HomSpace (p.comp l) q where
  toLinearMap := atOne l p q
  invFun := spread l p q
  left_inv := spread_atOne l p q
  right_inv := atOne_spread l p q

theorem reciprocity_at (F : HomSpace p (shift l q)) (v : V) :
    (reciprocity l p q F).val v = (F.val v).val 1 := rfl

theorem reciprocity_inverse (f : HomSpace (p.comp l) q) (v : V) (g : G) :
    (((reciprocity l p q).symm f).val v).val g = f.val (p g v) := rfl

end QV.OrbitClass
