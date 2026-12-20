import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8888s1

abbrev BlindHypergraph (n : ℕ) := List (Finset (Fin n))

def blindEdgeAt {n : ℕ} (H : BlindHypergraph n) (i : Fin H.length) : Finset (Fin n) := H.get i

def blindC4Free {n : ℕ} (H : BlindHypergraph n) : Prop :=
  ¬ ∃ (a b c d : Fin n) (i j k l : Fin H.length),
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    ({a, b} : Finset (Fin n)) ⊆ blindEdgeAt H i ∧
    ({b, c} : Finset (Fin n)) ⊆ blindEdgeAt H j ∧
    ({c, d} : Finset (Fin n)) ⊆ blindEdgeAt H k ∧
    ({d, a} : Finset (Fin n)) ⊆ blindEdgeAt H l

def blindExcess {n : ℕ} (H : BlindHypergraph n) : ℝ :=
  ∑ i : Fin H.length, (((blindEdgeAt H i).card : ℤ) - 3 : ℤ)
    |> fun z : ℤ => (z : ℝ)

def claim_1 : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ H : BlindHypergraph n, blindC4Free H →
      blindExcess H ≤ Real.sqrt 6 / 2 * (n : ℝ) ^ (3 / 2 : ℝ) + C * n) ∧
  ∃ H : ∀ n : ℕ, BlindHypergraph n,
    (∀ n, blindC4Free (H n)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 / (3 * Real.sqrt 3) - ε) * (n : ℝ) ^ (3 / 2 : ℝ) ≤ blindExcess (H n)

end Audit.A8888s1
