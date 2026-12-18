import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3381s4

open Finset

noncomputable def properColourings {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) : ℕ :=
  Nat.card {f : Fin n → Fin q // ∀ u v, G.Adj u v → f u ≠ f v}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (a : ℕ → ℤ),
    (∀ q : ℕ, (∑ i ∈ range (n+1), a i * (q : ℤ) ^ (n-i)) =
      (properColourings G q : ℤ)) →
    (∀ i ≤ n, 0 ≤ (-1 : ℤ)^i * a i) ∧
    (∀ i : ℕ, 0 < i → i < n → |a (i-1)| * |a (i+1)| < (a i)^2) ∧
    (∀ i j k : ℕ, i ≤ n → j ≤ n → k ≤ n →
      i < j → j < k → |a i| ≠ 0 → |a k| ≠ 0 → |a j| ≠ 0)

end Audit.A3381s4
