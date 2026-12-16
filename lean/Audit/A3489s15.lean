import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s15

def freeSpin (N m i : ℕ) : Prop := m < i ∧ i ≤ N - m

def spinAssignment (N m : ℕ) (s t : ℕ → ℤ) (i : ℕ) : ℤ :=
  if m < i ∧ i ≤ N - m then t i else s i

def chainValue (n : ℕ) (s : ℕ → ℤ) (a k : ℕ) : ℤ :=
  Finset.sum (Finset.range n) (fun j => s (a + j * k) * s (a + (j + 1) * k))

def claim_1 : Prop :=
  ∀ (N m a k n : ℕ) (s : ℕ → ℤ),
    1 ≤ k →
    1 ≤ n →
    2 * m ≤ N →
    (∀ i : ℕ, s i = 1 ∨ s i = -1) →
    1 ≤ a →
    a + n * k ≤ N →
    (∀ j : ℕ, 1 ≤ j → j ≤ n - 1 → freeSpin N m (a + j * k)) →
    (freeSpin N m a ∨ freeSpin N m (a + n * k)) →
    {u : ℤ | ∃ t : ℕ → ℤ, (∀ i : ℕ, t i = 1 ∨ t i = -1) ∧
      u = chainValue n (spinAssignment N m s t) a k} =
    {u : ℤ | ∃ j : ℕ, j ≤ n ∧ u = 2 * (j : ℤ) - (n : ℤ)}

end Audit.A3489s15
