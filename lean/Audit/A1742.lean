import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1742

open scoped BigOperators

def completeSimilarity {K : Type} [Field K] {n : Nat} (q : K) (i j : Fin n) : K :=
  if i = j then 1 else q

def completeWeighting {K : Type} [Field K] {n : Nat} (q : K) (w : Fin n → K) : Prop :=
  ∀ i, (∑ j, completeSimilarity q i j * w j) = 1

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] (n : Nat) (q : K), 0 < n →
    1 + ((n : K) - 1) * q ≠ 0 →
    (∃ w : Fin n → K, completeWeighting q w) ∧
      ∀ w : Fin n → K, completeWeighting q w →
        (∑ i, w i) = (n : K) / (1 + ((n : K) - 1) * q)

end Audit.A1742
