import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5075s32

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

-- Section 3, hypotheses of the disjunctive case. Commutativity
-- identifies the left and right forms of conditional distributivity.
def environment3 (F U : Binary) (k e : Grade) : Prop :=
  (⊥ < k ∧ k < ⊤) ∧ (⊥ < e ∧ e < ⊤) ∧ smooth F ∧ nullData F k ∧
    unitary U e ∧ sections U e ∧ U ⊤ ⊥ = ⊤ ∧ condLeft F U

def claim_1 : Prop :=
  ∀ (F U : Binary) (k e : Grade), environment3 F U k e →
    ∀ y u v p q s t, F y (U u v) = ⊤ → U (F p q) (F s t) = ⊤ →
      (y = ⊤ ∧ max u v = ⊤) ∧ ((p = ⊤ ∧ q = ⊤) ∨ (s = ⊤ ∧ t = ⊤))

end Audit.A5075s32
