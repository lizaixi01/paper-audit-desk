import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5075s5

abbrev Grade := Set.Icc (0:ℝ) 1
abbrev Binary := Grade → Grade → Grade

def risingOp (A : Binary) : Prop :=
  (∀ x, Monotone (A x)) ∧ (∀ y, Monotone (fun x => A x y))

def unitary (U : Binary) (e : Grade) : Prop :=
  risingOp U ∧ (∀ x, U x e = x) ∧ (∀ x y, U x y = U y x) ∧
    ∀ x y z, U (U x y) z = U x (U y z)

def condLeft (F U : Binary) : Prop :=
  ∀ x y z, U y z < ⊤ → F x (U y z) = U (F x y) (F x z)

def smooth (F : Binary) := Continuous (Function.uncurry F)

def nullData (F : Binary) (k : Grade) : Prop :=
  risingOp F ∧ (∀ x y, F x y = F y x) ∧ (∀ x y z, F (F x y) z = F x (F y z)) ∧
  (∀ x, x ≤ k → F ⊥ x = x) ∧ (∀ x, k ≤ x → F ⊤ x = x) ∧ ∀ x, F k x = k

def sections (U : Binary) (e : Grade) : Prop :=
  ContinuousOn (Function.uncurry U) (Set.Iic e ×ˢ Set.Iic e) ∧
  ContinuousOn (Function.uncurry U) (Set.Ici e ×ˢ Set.Ici e)

-- Section 3, hypotheses of the conjunctive case. Commutativity
-- identifies the left and right forms of conditional distributivity.
def environment3 (F U : Binary) (k e : Grade) : Prop :=
  (⊥ < k ∧ k < ⊤) ∧ (⊥ < e ∧ e < ⊤) ∧ smooth F ∧ nullData F k ∧
    unitary U e ∧ sections U e ∧ U ⊤ ⊥ = ⊥ ∧ condLeft F U

abbrev Fuzzy := Grade → Grade

noncomputable def extend (A : Binary) (f g : Fuzzy) (z : Grade) :=
  sSup {t : Grade | ∃ x y, A x y = z ∧ t = min (f x) (g y)}

def isConvexF (f : Fuzzy) : Prop :=
  ∀ x y z, x ≤ y → y ≤ z → min (f x) (f z) ≤ f y

def distribution (F U : Binary) : Prop :=
  ∀ f : Fuzzy, isConvexF f → ∀ (g h : Fuzzy) (z : Grade),
    extend F f (extend U g h) z = extend U (extend F f g) (extend F f h) z

def claim_1 : Prop :=
  ∀ (F U : Binary) (k e : Grade), environment3 F U k e → distribution F U

end Audit.A5075s5
