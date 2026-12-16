import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s16

noncomputable def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) :=
  SimpleGraph.fromRel (fun v w => ∃ i : Fin n, v i ≠ w i ∧ ∀ j : Fin n, j ≠ i → v j = w j)

noncomputable def totalDominationNumber (V : Type*) [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {s : ℕ | ∃ S : Finset V, S.card = s ∧ ∀ v : V, ∃ w ∈ S, G.Adj v w}

def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    totalDominationNumber (Fin (2 ^ k + 1) → Bool) (hypercube (2 ^ k + 1)) = 2 ^ (2 ^ k - k + 1) ∧
    totalDominationNumber (Fin (2 ^ k) → Bool) (hypercube (2 ^ k)) = 2 ^ (2 ^ k - k)

end Audit.A3461s16
