import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3345s4

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n →
    Finset.sum (Nat.divisors n)
        (fun r : ℕ => (-1 : ℤ) ^ ((r + 1) * (n / r + 1)) * (r : ℤ))
      = Finset.sum ((Nat.divisors n).filter (fun d : ℕ => ¬ (4 ∣ d)))
          (fun d : ℕ => (d : ℤ))

end Audit.A3345s4
