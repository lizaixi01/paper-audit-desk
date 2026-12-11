import Mathlib

set_option autoImplicit false

namespace Audit.A2405s3

def kStarGraph (n k : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j => i.val < k)

noncomputable def prod2 {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ∏ v : Fin n, (G.neighborSet v).ncard ^ (G.neighborSet v).ncard

def claim_1 : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → k + 1 ≤ n →
    prod2 (kStarGraph n k) = (n - k) ^ (k * (n - k)) * k ^ (k * (n - k))

end Audit.A2405s3
