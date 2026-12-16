import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s30

def claim_1 : Prop :=
  ∀ (J : Type) [Countable J] (a : J → ℕ+ → ℂ),
    (∀ i : J, ∃ M : ℝ, ∀ n : ℕ+, ‖a i n‖ ≤ M) →
    ∃ (X : Type) (_ : MetricSpace X), CompactSpace X ∧
      ∃ (S : X → X), Continuous S ∧
        ∃ (F : J → C(X, ℂ)) (x : X),
          Dense (Set.range (fun n : ℕ => S^[n] x)) ∧
            ∀ (n : ℕ+) (i : J), a i n = F i (S^[(n : ℕ)] x)

end Audit.A3307s30
