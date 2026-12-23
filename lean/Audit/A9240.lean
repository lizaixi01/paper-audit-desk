import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9240

def solutionCount (n k d : ℕ) : ℕ :=
  (Finset.univ.filter (fun t : Fin k → Fin (n + 1) =>
    (∑ i, (t i).val) = n ∧ ∀ i, d ≤ (t i).val)).card

def claim_1 : Prop :=
  ∀ n k d : ℕ, k ≤ n → d * k ≤ n →
    solutionCount n k d = Nat.choose (n - k * (d - 1) - 1) (k - 1)

end Audit.A9240
