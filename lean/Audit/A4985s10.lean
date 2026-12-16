import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s10

-- Remark 3.2, p. 9. Only the order data of Theorem 3.1 enter this
-- calculation. The neutral element of U* on [0,r] belongs to [0,r].
def qloCmp {L : Type} [Lattice L] (x y : L) : Prop :=
  x ≤ y ∨ y ≤ x

def qloBoth {L : Type} [Lattice L] (e r x : L) : Prop :=
  ¬ qloCmp x e ∧ ¬ qloCmp x r

-- The two allowed ranges for q give the same conditional rule.
-- This does not assert equality of the operations at two different q's.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r e q : L),
    ⊥ < r → r < ⊤ → e ≤ r →
    ((⊥ < q ∧ q < e) ∨ (¬ qloCmp q e ∧ qloCmp q r)) →
    (∀ x y : L, qloBoth e r x → qloBoth e r y → x ≠ y → x ⊔ y = ⊤) →
    (∀ x : L, qloBoth e r x → ¬ qloCmp x q → x ⊔ q = ⊤) →
    ∀ i : L, qloBoth e r i →
      (qloCmp q i → q < i ∧
        ∀ k : L, qloBoth e r k → (i ⊔ k) ⊔ q = i ⊔ k) ∧
      (¬ qloCmp i q →
        ∀ k : L, qloBoth e r k → (i ⊔ k) ⊔ q = ⊤)

end Audit.A4985s10
