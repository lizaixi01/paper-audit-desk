import Mathlib

set_option autoImplicit false

namespace Audit.A2495s7

def claim_1 : Prop :=
  ∃ m h e : ℕ,
    m = 7 ∧
    h = 6 ∧
    h = m - 1 ∧
    e = ((3 ^ (m - 1) - 1) / 2 + 3 ^ h + 1) ∧
    e = 1094 ∧
    (∀ (K : Type) [Field K] [Fintype K], Fintype.card K = 3 ^ m →
      Set.ncard {x : K | (x + 1) ^ e + x ^ e + 1 = 0} = 1094) ∧
    (∀ (K : Type) [Field K] [Fintype K], Fintype.card K = 3 ^ m →
      ¬ ∀ x : K, ((x + 1) ^ e + x ^ e + 1 = 0 ↔ x = 1))

end Audit.A2495s7
