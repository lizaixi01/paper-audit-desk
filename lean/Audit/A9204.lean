import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9204

def x2605_20976_compValue (a b c : ℕ) (Q : Finset ℕ) (e : ℕ → ℕ) : ℚ :=
  5 / ((2 : ℚ) ^ (a + 2) + 1) + 10 / ((3 : ℚ) ^ (b + 1) + 1)
    + 6 / ((5 : ℚ) ^ (c + 1) + 1)
    + ∑ q ∈ Q, 1 / ((q : ℚ) ^ (e q) + 1)

def claim_1 : Prop :=
  ∀ Q : Finset ℕ,
    (∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5} : Finset ℕ)) →
      (∀ a a' b c : ℕ, ∀ e : ℕ → ℕ,
        (∀ r ∈ Q, 1 ≤ e r) → a < a' →
          x2605_20976_compValue a' b c Q e < x2605_20976_compValue a b c Q e)
      ∧ (∀ a b b' c : ℕ, ∀ e : ℕ → ℕ,
        (∀ r ∈ Q, 1 ≤ e r) → b < b' →
          x2605_20976_compValue a b' c Q e < x2605_20976_compValue a b c Q e)
      ∧ (∀ a b c c' : ℕ, ∀ e : ℕ → ℕ,
        (∀ r ∈ Q, 1 ≤ e r) → c < c' →
          x2605_20976_compValue a b c' Q e < x2605_20976_compValue a b c Q e)
      ∧ (∀ a b c : ℕ, ∀ e e' : ℕ → ℕ,
          (∀ r ∈ Q, 1 ≤ e r ∧ 1 ≤ e' r) →
          ∀ q ∈ Q, e q < e' q →
            (∀ r ∈ Q, r ≠ q → e' r = e r) →
              x2605_20976_compValue a b c Q e' < x2605_20976_compValue a b c Q e)

end Audit.A9204
