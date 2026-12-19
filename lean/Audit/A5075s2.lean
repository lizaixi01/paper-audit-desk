import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5075s2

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


def mixed (e x y : Truth) : Prop := (x < e ∧ e < y) ∨ (y < e ∧ e < x)

def rule34 (U : Op) (g : Truth → Truth) (x y : Truth) : Prop :=
  ((y < g x ∨ (y = g x ∧ x < g (g x))) → U x y = min x y) ∧
  ((g x < y ∨ (y = g x ∧ g (g x) < x)) → U x y = max x y) ∧
  ((y = g x ∧ x = g (g x)) → U x y = x ∨ U x y = y)

-- Symmetry is read literally for the graph of the function.
def claim_1 : Prop :=
  ∀ (e : Truth) (U : Op), ⊥ < e → e < ⊤ →
    ((unitOp U e ∧ ∀ x, U x x = x) ↔
      ∃ g : Truth → Truth, Antitone g ∧ (∀ x y, g x = y ↔ g y = x) ∧ g e = e ∧
        (∀ x y, mixed e x y → rule34 U g x y) ∧
        ∀ x y, y = g x → x = g (g x) → U x y = U y x)

end Audit.A5075s2
