import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3749s12

def claim_1 : Prop :=
  ∀ (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A]
    (r : A → B → Prop) [∀ a b, Decidable (r a b)]
    (X : ℝ),
    (0 < X) →
    (X > (Fintype.card B : ℝ)) →
    (∃ c : ℝ, 0 < c ∧ c * X ≤ ((Finset.univ : Finset (A × B)).filter (fun p => r p.1 p.2)).card) →
    (∃ c : ℝ, 0 < c ∧ c * (X ^ 2 / (Fintype.card B : ℝ)) ≤
      ((Finset.univ : Finset ((A × A) × B)).filter (fun t =>
        t.1.1 ≠ t.1.2 ∧ r t.1.1 t.2 ∧ r t.1.2 t.2)).card)

end Audit.A3749s12
