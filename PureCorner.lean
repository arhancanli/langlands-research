import PureOperators

/-! Coinduce from an averaging idempotent.  In the application,
    A is a crossed product and ρ a compression to the invariant algebra. -/
noncomputable section
namespace QV.Pure
open Module

variable {k A V : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V]

def vectors (e : A) (ρ : A →ₗ[k] End k V) : Submodule k (A →ₗ[k] V) where
  carrier := {f | ∀ a b, f (a*e*b) = ρ a (f b)}
  zero_mem' := by intro a b; simp
  add_mem' := by
    intro f g hf hg a b
    simp only [LinearMap.add_apply,map_add,hf a b,hg a b]
  smul_mem' := by
    intro c f hf a b
    simp only [LinearMap.smul_apply,map_smul,hf a b]

variable {e : A} {ρ : A →ₗ[k] End k V}

def act (x : A) : End k (vectors e ρ) where
  toFun f := ⟨f.val.comp (LinearMap.mulRight k x), by
    intro a b
    change f.val (a*e*b*x) = ρ a (f.val (b*x))
    rw [mul_assoc (a*e) b x]
    exact f.property a (b*x)⟩
  map_add' := by intro f g; ext a; rfl
  map_smul' := by intro c f; ext a; rfl

theorem act_comm {d x : A} (h : d*x-x*d=1) :
    act (e:=e) (ρ:=ρ) d * act x - act x * act d = 1 := by
  ext f a
  change f.val (a*d*x) - f.val (a*x*d) = f.val a
  rw [← map_sub, mul_assoc, mul_assoc, ← mul_sub, h, mul_one]

theorem corner_nontrivial [Nontrivial V] (h1 : ρ 1 = 1)
    (hπ : ∀ u v, ρ (u*e*v) = ρ u * ρ v) : Nontrivial (vectors e ρ) := by
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  let f : A →ₗ[k] V :=
    { toFun := fun a => ρ a v
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have hf : f ∈ vectors e ρ := by
    intro a b
    change ρ (a*e*b) v = _
    rw [hπ]
    rfl
  refine ⟨⟨⟨f,hf⟩,0,fun heq => hv ?_⟩⟩
  have hx := congrArg (fun u : vectors e ρ => u.val 1) heq
  change ρ 1 v = 0 at hx
  rwa [h1, Module.End.one_apply] at hx

variable {ι : Type*} [Fintype ι]

def values (r : ι → A) : vectors e ρ →ₗ[k] (ι → V) where
  toFun f := fun i => f.val (r i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def generators (e : A) (r : ι → A) :=
  ∀ a, ∃ u : ι → A, e*a = ∑ i, e * (u i * e * r i)

theorem generated_eval (h1 : ρ 1 = 1) (f : vectors e ρ) (a : A) :
    f.val (e*a) = f.val a := by
  simpa only [one_mul,h1,Module.End.one_apply] using f.property 1 a

theorem eval_injective (h1 : ρ 1 = 1) {r : ι → A} (hg : generators e r) :
    Function.Injective (values (e:=e) (ρ:=ρ) r) := by
  intro f g hfg
  ext a
  obtain ⟨u,hu⟩ := hg a
  change f.val a = g.val a
  rw [← generated_eval h1 f a, ← generated_eval h1 g a, hu, map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have eq : f.val (r i) = g.val (r i) := congrFun hfg i
  rw [generated_eval h1, generated_eval h1, f.property, g.property, eq]

theorem no_corner [CharZero k] [FiniteDimensional k V] [Nontrivial V]
    (h1 : ρ 1 = 1) (hπ : ∀ u v, ρ (u*e*v) = ρ u * ρ v)
    {r : ι → A} (hg : generators e r)
    {d x : A} (h : d*x-x*d=1) : False := by
  have : Nontrivial (vectors e ρ) := corner_nontrivial h1 hπ
  have : FiniteDimensional k (vectors e ρ) :=
    FiniteDimensional.of_injective _ (eval_injective h1 hg)
  exact no_weyl _ _ (act_comm (e:=e) (ρ:=ρ) h)

end QV.Pure
