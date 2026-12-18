import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s17

open Finset

def irregularPairs {m : ℕ} (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] :=
  (univ : Finset (Fin m × Fin m)).filter fun ij => (Fᶜ).Adj ij.1 ij.2

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (ξ ε : ℝ), 0 < ξ → ξ < 1 / 10 →
    0 < ε → ε < (ξ / (20 * ((k : ℝ) + 2) ^ 2)) ^ 2 →
    ∀ (m : ℕ), Nat.ceil (1 / ε) ≤ m →
    ∀ (F : SimpleGraph (Fin m)) [DecidableRel F.Adj],
      ((irregularPairs F).card : ℝ) ≤ ε * (m : ℝ) ^ 2 →
      (F.edgeFinset.card : ℝ) ≥ (1 - ε) * (m : ℝ) ^ 2

end Audit.A3465s17
