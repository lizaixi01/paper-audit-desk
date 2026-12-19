import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5075s13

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

def weakCont (U : Op) (e : Truth) : Prop :=
  ContinuousOn (Function.uncurry U) ((Set.Iic e) ×ˢ (Set.Iic e)) ∧
  ContinuousOn (Function.uncurry U) ((Set.Ici e) ×ˢ (Set.Ici e))

def fromLeft (F U : Op) : Prop :=
  ∀ x y z, U y z < ⊤ → F x (U y z) = U (F x y) (F x z)

def onlyOne (P Q : Prop) : Prop := (P ∨ Q) ∧ ¬ (P ∧ Q)

def productTail (F : Op) (a : Truth) : Prop :=
  ∀ x y, a ≤ x → a ≤ y → a ≤ F x y ∧ (F x y).val = x.val * y.val

def separate (F : Op) (k : Truth) : Prop :=
  ∀ x y, x ≤ k → k ≤ y → F x y = k ∧ F y x = k

-- A and B are the two restrictions of F. Continuity and monotonicity restrict.
def restrictedUnits (F : Op) (k : Truth) : Prop :=
  (∀ x, x ≤ k → F ⊥ x = x ∧ F x ⊥ = x) ∧
  (∀ x, k ≤ x → F ⊤ x = x ∧ F x ⊤ = x) ∧ separate F k

def cutSum (S : Op) (a : Truth) : Prop :=
  ∀ x y, (S x y).val =
    if a ≤ x ∧ a ≤ y then min 1 (x.val + y.val - a.val) else (max x y).val

def claim_1 : Prop :=
  ∀ (F S : Op) (k : Truth), relaxed F k → Continuous (Function.uncurry F) →
    unitOp S ⊥ → Continuous (Function.uncurry S) →
      (fromLeft F S ↔ onlyOne (∀ x y, S x y = max x y)
        (∃ a : Truth, k ≤ a ∧ a < ⊤ ∧ cutSum S a ∧ restrictedUnits F k ∧ productTail F a))

end Audit.A5075s13
