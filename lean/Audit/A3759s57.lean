import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s57

def strongStatement (r d k n : ℕ) : Prop :=
  n = k + k / r + d - 2 ∧
    ∃ partition : Finset (Finset ℕ),
      (∀ s ∈ partition, s.card = r + 1) ∧
        ∀ s ∈ partition, ∀ t ∈ partition, s ≠ t → s ∩ t = ∅

def claim_1 : Prop :=
  ∀ r d k n : ℕ, r ∣ k → strongStatement r d k n → r < d + 3

end Audit.A3759s57
