import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3887s3

noncomputable def vertexDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Nat.card ({w : Fin n // G.Adj v w})

noncomputable def triangleCount (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card ({s : Finset (Fin n) // s.card = 3 ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v})

noncomputable def claim_1 : Prop :=
  ∀ n d q r : ℕ,
    1 ≤ n →
    1 ≤ d →
    n = q * (d + 1) + r →
    0 ≤ r →
    r ≤ d →
    ∀ G : SimpleGraph (Fin n),
      (∀ v : Fin n, vertexDegree G v ≤ d) →
      triangleCount n G ≤ q * Nat.choose (d + 1) 3 + Nat.choose r 3

end Audit.A3887s3
