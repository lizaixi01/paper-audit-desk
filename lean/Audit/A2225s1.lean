import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2225s1

def edgeSum : List (Finset ℕ) → ℕ
  | [] => 0
  | h :: hs => h.card + edgeSum hs

def claim_1 : Prop :=
  ∀ (s t : ℕ) (H₁ H₂ : List (Finset ℕ)),
    1 ≤ s ∧ s ≤ t →
    (edgeSum (H₁ ++ H₂) = edgeSum H₁ + edgeSum H₂) ∧
    ((∀ h ∈ H₂, h.card < s + s * (s - 1) * (t - 1) + t) →
      edgeSum H₂ ≤ (s + s * (s - 1) * (t - 1) + t) * H₂.length)

end Audit.A2225s1
