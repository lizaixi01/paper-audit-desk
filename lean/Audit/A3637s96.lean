import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s96

def ripsSimplexes {X : Type} [MetricSpace X] (d : ℝ) (U : Set X) : Set (Finset X) :=
  {s | s.Nonempty ∧ (↑s : Set X) ⊆ U ∧ ∀ x y : s, dist (x : X) y ≤ d}

def separated {X : Type} [MetricSpace X] (d : ℝ) (C : Set (Set X)) : Prop :=
  ∀ U V : Set X, U ∈ C → V ∈ C → U ≠ V → ∀ x ∈ U, ∀ y ∈ V, d ≤ dist x y

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] (C : Set (Set X)) (d : ℝ),
    C.Countable → 0 ≤ d → (∀ x : X, ∀ r : ℝ, (Metric.closedBall x r).Finite) →
    (∀ x y : X, x ≠ y → 1 ≤ dist x y) → separated d C →
    (⋃ U ∈ C, ripsSimplexes d U) = ripsSimplexes d (⋃ U ∈ C, U)

end Audit.A3637s96
