import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3269s56

def coefficients (q p j : ℕ) : ℕ :=
  (q / p - 1).choose (j / p)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (p : ℕ) (F : Type) [Fintype F] [Field F] [CharP F p],
    let q := Fintype.card F
    ∀ k c : ℕ, 2 ≤ c → c ≤ q → 0 < k → 2 * k ≤ q - c →
      ∀ j : ℕ, j + 2 ≤ k →
        coefficients q p j * coefficients q p (j + 2) ≤
          coefficients q p (j + 1) * coefficients q p (j + 1)

end Audit.A3269s56
