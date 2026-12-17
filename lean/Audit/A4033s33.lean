import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4033s33

def adjacent33 (A B : Finset ℕ) : Prop :=
  ((A \ B) ∪ (B \ A)).card = 2

-- A simple cycle has at least three vertices. The last edge returns to index 0.
def hamiltonian33 (V : Finset (Finset ℕ)) : Prop :=
  3 ≤ V.card ∧
  ∃ f : ℕ → Finset ℕ,
    (∀ A : Finset ℕ, A ∈ V ↔ ∃ j : ℕ, j < V.card ∧ f j = A) ∧
    (∀ i j : ℕ, i < V.card → j < V.card → f i = f j → i = j) ∧
    ∀ j : ℕ, j < V.card → adjacent33 (f j) (f ((j + 1) % V.card))

-- Fact 7, Hamiltonicity assertion in the proof. Both endpoint sizes are included.
def claim_1 : Prop :=
  ∀ (M : Finset ℕ) (s : ℕ), s ≤ M.card → hamiltonian33 (M.powersetCard s)

end Audit.A4033s33
