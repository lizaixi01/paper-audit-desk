import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3749s2

def claim_1 : Prop :=
  ∀ (q : ℕ) [Fact (Nat.Prime q)] (A B : Finset (ZMod q)) (C K : ℕ),
    C ≥ 1 → K ≥ 1 → A.Nonempty → B.Nonempty →
    ((A ×ˢ B).image (fun p => p.1 + p.2)).card ≤ C * K ^ C * A.card ∨
    ((A ×ˢ B).image (fun p => p.1 - p.2)).card ≤ C * K ^ C * A.card →
    ∃ (X : Finset (ZMod q)), X.card ≤ C * K ^ C ∧
      ∀ b ∈ B, ∃ x ∈ X, ∃ a ∈ A, ∃ a' ∈ A, b = x + (a - a')

end Audit.A3749s2
