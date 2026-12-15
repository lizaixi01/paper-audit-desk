import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s15

def floorHalf (n : ℕ) : ℕ := n / 2

def claim_1 : Prop :=
  ∀ A : ℕ → ℕ → ℂ,
    (∑' (n : ℕ), ∑' (k : ℕ), A n k) =
      ∑' (n : ℕ), ∑ k ∈ Finset.range (floorHalf n + 1), A n (n - 2 * k)

end Audit.A3064s15
