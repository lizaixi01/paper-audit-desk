import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4299s38

-- Equation (9) in the proof of Theorem 3. A loopless undirected
-- graph is encoded by its neighbourhoods on n labelled vertices.
def claim_1 : Prop :=
  ∀ n k l : ℕ, k ≤ l →
  ∀ N : Fin n → Finset (Fin n),
    (∀ v, v ∉ N v) → (∀ v w, w ∈ N v ↔ v ∈ N w) →
    (∀ v w, w ∈ N v → (N v ∩ N w).card ≤ k) →
    (∀ v w, v ≠ w → (N v ∩ N w).card ≤ l) →
    ∀ u : Fin n,
    let A := N u
    let B := Finset.univ \ insert u A
    let e := ((A ×ˢ B).filter fun p => p.2 ∈ N p.1).card
    let outCount := ∑ v ∈ A, (N v ∩ B).card
    -- Retain the printed index set A in the third sum.
    let inCount := ∑ v ∈ A, (N v ∩ A).card
    (∑ v ∈ A, (((N v).card : ℤ) - k - 1)) ≤ (outCount : ℤ) ∧
    outCount = e ∧ e = inCount ∧
    (inCount : ℤ) ≤ ((n : ℤ) - (N u).card - 1) * l

end Audit.A4299s38
