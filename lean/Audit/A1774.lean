import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

namespace Audit.A1774

def ramseyForTwoEdges (n : Nat) : Prop :=
  ∀ color : Fin n → Fin n → Fin n → Bool,
    ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ color a b c = color b c d

def partitionBoxTwo : Nat :=
  Fintype.card {p : Fin 3 × Fin 3 // p.2 ≤ p.1}

def claim_1 : Prop :=
  ramseyForTwoEdges (partitionBoxTwo + 1) ∧
    (∀ n < partitionBoxTwo + 1, ¬ ramseyForTwoEdges n)

end Audit.A1774
