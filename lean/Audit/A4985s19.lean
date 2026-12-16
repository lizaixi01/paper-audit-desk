import Mathlib.Order.BoundedOrder.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s19

def r35Incomp {L : Type} [Lattice L] (x a : L) : Prop :=
  ¬ x ≤ a ∧ ¬ a ≤ x

def r35Both {L : Type} [Lattice L] (x e ρ : L) : Prop :=
  r35Incomp x e ∧ r35Incomp x ρ

-- Represent an operation on [0,a] by a total function. Only its restriction
-- to that square is constrained, and closure there is part of Definition 2.5.
def r35Uninorm {L : Type} [Lattice L] [BoundedOrder L]
    (a e : L) (U : L → L → L) : Prop :=
  e ≤ a ∧
  (∀ x y, x ≤ a → y ≤ a → U x y ≤ a) ∧
  (∀ x y, x ≤ a → y ≤ a → U x y = U y x) ∧
  (∀ x y z, x ≤ a → y ≤ a → z ≤ a → U (U x y) z = U x (U y z)) ∧
  (∀ x y z, x ≤ a → y ≤ a → z ≤ a → x ≤ y →
    U x z ≤ U y z ∧ U z x ≤ U z y) ∧
  (∀ x, x ≤ a → U e x = x ∧ U x e = x)

def r35Ub {L : Type} [Lattice L] [BoundedOrder L]
    (a e : L) (U : L → L → L) : Prop :=
  r35Uninorm a e U ∧
  (∀ x y, x ≤ a → y ≤ a → U x y ≤ e → x ≤ e ∧ y ≤ e)

def r35Umax {L : Type} [Lattice L] [BoundedOrder L]
    (a e : L) (U : L → L → L) : Prop :=
  e ≠ ⊥ ∧ e ≠ a ∧ r35Uninorm a e U ∧
  (∀ x y, x < e → y ≤ a → ¬ y ≤ e → U x y = y)

-- Equation (1), with the same formula at the endpoint ρ = 1.
open scoped Classical in
noncomputable def r35Extension {L : Type} [Lattice L] [BoundedOrder L]
    (ρ e q : L) (U : L → L → L) (x y : L) : L :=
  if x ≤ ρ ∧ y ≤ ρ then U x y
  else if ¬ x ≤ ρ ∧ y ≤ e then x
  else if x ≤ e ∧ ¬ y ≤ ρ then y
  else if r35Both x e ρ ∧ r35Both y e ρ then x ⊔ y ⊔ q
  else ⊤

-- Remark 3.5 (1) explicitly leaves the proper-interval setting.
-- For (2) and (3) use the common hypotheses of Theorem 3.1. Unlike
-- Remark 3.12, this remark does not explicitly assume a uninorm extension.
-- Definition 2.6 requires e interior to [0,ρ] for (3).
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L],
    (∀ (e q : L) (U : L → L → L), r35Uninorm ⊤ e U →
      r35Extension ⊤ e q U = U) ∧
    (∀ (ρ e q : L) (U : L → L → L),
      ρ ≠ ⊥ → ρ ≠ ⊤ → r35Uninorm ρ e U →
      ((⊥ < q ∧ q < e) ∨ (r35Incomp q e ∧ (q ≤ ρ ∨ ρ ≤ q))) →
      (∀ x y, r35Both x e ρ → r35Both y e ρ → x ≠ y → x ⊔ y = ⊤) →
      (∀ x, r35Both x e ρ → r35Incomp x q → x ⊔ q = ⊤) →
      (r35Ub ρ e U → r35Ub ⊤ e (r35Extension ρ e q U)) ∧
      (⊥ < e → e < ρ → (r35Umax ⊤ e (r35Extension ρ e q U) ↔ r35Umax ρ e U)))

end Audit.A4985s19
