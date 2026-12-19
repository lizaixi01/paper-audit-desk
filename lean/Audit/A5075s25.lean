import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5075s25

abbrev Truth := Set.Icc (0:ℝ) 1
abbrev Op := Truth → Truth → Truth

def orderPreserving (F : Op) : Prop :=
  (∀ x, Monotone (F x)) ∧ (∀ y, Monotone (fun x => F x y))

def relaxed (F : Op) (k : Truth) : Prop :=
  orderPreserving F ∧
  (∀ x, x ≤ k → F ⊥ x = x) ∧ (∀ x, k ≤ x → F ⊤ x = x) ∧
  (∀ x, F k x = k ∧ F x k = k)

def unitOp (U : Op) (e : Truth) : Prop :=
  orderPreserving U ∧ (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧ ∀ x, U x e = x


-- Read the exclusivity sentence after Remark 3.1 as a classification by the two formulas.
def claim_1 : Prop :=
  ∀ (e : Truth) (U : Op), ⊥ < e → e < ⊤ → unitOp U e → (∀ x, U x x = x) →
    (∀ x y, U x y = if e ≤ x ∧ e ≤ y then max x y else min x y) ∨
    (∀ x y, U x y = if x ≤ e ∧ y ≤ e then min x y else max x y)

end Audit.A5075s25
