import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s15

def cosetMinimum (q m a : ℕ) : Prop :=
  a < q ^ m - 1 ∧ ∀ j < m, a ≤ (a * q ^ j) % (q ^ m - 1)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (q m : ℕ), IsPrimePow q → 4 ≤ m →
    let d₂ := (q - 1) * q ^ (m - 1) - 1 - q ^ ((m - 1) / 2)
    let d₃ := (q - 1) * q ^ (m - 1) - 1 - q ^ ((m + 1) / 2)
    cosetMinimum q m d₃ ∧ d₃ < d₂ ∧
      (∀ x : ℕ, cosetMinimum q m x → x < d₂ → x ≤ d₃) ∧
      d₃ = m

end Audit.A3424s15
