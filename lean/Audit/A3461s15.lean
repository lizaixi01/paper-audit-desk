import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s15

def hypercubeAdj (n : ℕ) (u v : Fin n → Bool) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j ≠ i → u j = v j) ∧ u i ≠ v i

def isDominationNumber (n m : ℕ) : Prop :=
  (∃ S : Finset (Fin n → Bool), S.card = m ∧
    ∀ v : Fin n → Bool, v ∈ S ∨ ∃ u ∈ S, hypercubeAdj n v u) ∧
  (∀ S : Finset (Fin n → Bool),
    (∀ v : Fin n → Bool, v ∈ S ∨ ∃ u ∈ S, hypercubeAdj n v u) → m ≤ S.card)

def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    isDominationNumber (2^k - 1) (2^(2^k - k - 1)) ∧
    isDominationNumber (2^k) (2^(2^k - k))

end Audit.A3461s15
