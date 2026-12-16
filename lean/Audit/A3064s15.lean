import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s15

def claim_1 : Prop :=
  ∀ A : ℕ → ℕ → ℝ, Summable (Function.uncurry A) →
    (∑' n : ℕ, ∑' k : ℕ, A n k)
      = ∑' n : ℕ, Finset.sum (Finset.range (n / 2 + 1)) (fun k => A n (n - 2 * k))

end Audit.A3064s15
