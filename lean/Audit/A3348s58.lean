import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s58

def coefficients (q p k c j : ℕ) : ℕ :=
  (k - j + (c - 2)).choose (c - 2) * (q / p - 1).choose (j / p)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (p : ℕ) (F : Type) [Fintype F] [Field F] [CharP F p],
    let q := Fintype.card F
    ∀ k c : ℕ, 2 ≤ c → c ≤ q → 0 < k → 2 * k ≤ q - c →
      ∃ top : ℕ, top ≤ k ∧
        (∀ j : ℕ, j < top → coefficients q p k c j ≤ coefficients q p k c (j + 1)) ∧
        (∀ j : ℕ, top ≤ j → j < k → coefficients q p k c (j + 1) ≤ coefficients q p k c j)

end Audit.A3348s58
