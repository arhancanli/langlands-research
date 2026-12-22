import RigidTangent

/-! Transport the matrix multiplication over first-order dual numbers,
then pass from its invariance to a common tangent splitting. -/
noncomputable section
namespace QV.Rigidity
variable {ι K : Type} [Fintype ι] [Field K]
abbrev Jet (ι K : Type) := Mat ι K × Mat ι K

def changeJet (X : Operator ι K) (v : Jet ι K) : Jet ι K :=
  (v.1, v.2 + X v.1)

def jetMul (v w : Jet ι K) : Jet ι K :=
  (v.1*w.1,v.2*w.1+v.1*w.2)

def pulled (X : Operator ι K) (v w : Jet ι K) :=
  changeJet (-X) (jetMul (changeJet X v) (changeJet X w))

omit [Fintype ι] in
theorem jet_inverse (X : Operator ι K) (v : Jet ι K) :
    changeJet (-X) (changeJet X v) = v := by simp [changeJet]

omit [Fintype ι] in
theorem jet_first_order (X Y : Operator ι K) (v : Jet ι K) :
    changeJet (X+Y) v = changeJet X (changeJet Y v) := by
  simp [changeJet]
  abel

theorem pulled_formula (X : Operator ι K) (v w : Jet ι K) :
    pulled X v w = ((jetMul v w).1, (jetMul v w).2 + variation X v.1 w.1) := by
  simp only [pulled,changeJet,jetMul,variation,LinearMap.neg_apply,mul_add,add_mul]
  congr 1
  abel

def actJet (g h : Mat ι K) (v : Jet ι K) : Jet ι K :=
  (g*v.1*h, g*v.2*h)

theorem linearized (g h : Mat ι K) (X : Operator ι K)
    (he : ∀ v w, actJet g h (pulled X (actJet h g v) (actJet h g w)) = pulled X v w)
    (a b : Mat ι K) :
    g * variation X (h*a*g) (h*b*g) * h = variation X a b := by
  have e := congrArg Prod.snd (he (a,0) (b,0))
  simpa only [pulled_formula,actJet,jetMul,mul_zero,zero_mul,zero_add] using e

theorem infinitesimal_rigidity [DecidableEq ι] (hn : (Fintype.card ι : K) ≠ 0)
    {Γ : Type} (X : Operator ι K) (g h : Γ → Mat ι K)
    (hg : ∀ s, g s*h s = 1) (hh : ∀ s, h s*g s = 1)
    (he : ∀ s v w, actJet (g s) (h s)
      (pulled X (actJet (h s) (g s) v) (actJet (h s) (g s) w)) = pulled X v w) :
    ∃ (A : Mat ι K) (Z : Operator ι K),
      (∀ v, changeJet X v = changeJet (innerOp A) (changeJet Z v)) ∧
      ∀ s, transport (g s) (h s) Z = Z := by
  obtain ⟨A,Z,eq,hz⟩ := simultaneous_correction hn X g h hg hh
    (fun s => linearized _ _ _ (he s))
  exact ⟨A,Z,fun v => eq.symm ▸ jet_first_order (innerOp A) Z v,hz⟩

end QV.Rigidity
