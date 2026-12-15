import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s9

def IsSpin (x : ℤ) : Prop := x = 1 ∨ x = -1

def FreeSpin (N m i : ℕ) : Prop := m + 1 ≤ i ∧ i ≤ N - m

def FixedSpin (N m i : ℕ) : Prop := 1 ≤ i ∧ i ≤ N ∧ ¬ FreeSpin N m i

def claim_1 : Prop :=
  ∀ (N m k i : ℕ) (s : ℕ → ℤ),
    (∀ j, 1 ≤ j → j ≤ N → IsSpin (s j)) →
    1 ≤ k → k ≤ N - 1 →
    k ≤ i → 1 ≤ i - k → i + k ≤ N →
    FreeSpin N m i →
    FixedSpin N m (i - k) →
    FixedSpin N m (i + k) →
    s (i - k) ≠ s (i + k) →
    s (i - k) * s i + s i * s (i + k) = s i * (s (i - k) + s (i + k)) ∧
      s (i - k) * s i + s i * s (i + k) = 0

end Audit.A3489s9
