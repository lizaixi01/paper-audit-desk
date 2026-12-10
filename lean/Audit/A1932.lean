import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

namespace Audit.A1932

def pathCover (m : Nat) (c : Finset Nat) : Prop :=
  ∀ j : Nat, j+1 < m → j ∈ c ∨ j+1 ∈ c

def claim_1 : Prop :=
  ∀ (l : Nat) (m : Fin l → Nat) (c : Fin l → Finset Nat),
    (∀ i, pathCover (m i) (c i)) →
    (∑ i, m i / 2) ≤ (∑ i, (c i).card) ∧
    (∑ i, (m i - 1)) ≤ 2*(∑ i, m i / 2)

end Audit.A1932
