import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s1

def IsDistanceRegularWith (V : Type) [Fintype V]
    (X : SimpleGraph V) (d : ℕ) (b c : ℕ → ℕ) : Prop :=
  X.Connected ∧
  (∀ u v : V, X.dist u v ≤ d) ∧
  (∃ u v : V, X.dist u v = d) ∧
  (∀ i : ℕ, i < d → ∀ u v : V, X.dist u v = i →
    Nat.card {w : V // X.Adj v w ∧ X.dist u w = i + 1} = b i) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ d → ∀ u v : V, X.dist u v = i →
    Nat.card {w : V // X.Adj v w ∧ X.dist u w = i - 1} = c i)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (X : SimpleGraph V) (d : ℕ) (b c : ℕ → ℕ),
    IsDistanceRegularWith V X d b c →
    (1 < d → b 1 < b 0) ∧
    (∀ i : ℕ, 1 ≤ i → i + 1 < d → b (i + 1) ≤ b i) ∧
    (0 < d → 0 < b (d - 1)) ∧
    (0 < d → c 1 = 1) ∧
    (∀ i : ℕ, 1 ≤ i → i + 1 ≤ d → c i ≤ c (i + 1)) ∧
    (0 < d → c d ≤ b 0)

end Audit.A3528s1
