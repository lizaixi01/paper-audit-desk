import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s20

noncomputable def associatedMeasure {X : Type} [DecidableEq X] (p : ℝ) (U : Finset X) (x : X) : ℝ :=
  if x ∈ U then p⁻¹ else 0

noncomputable def normalizedRestriction {X : Type} [DecidableEq X] (p q : ℝ) (f : X → ℝ) (V : Finset X) (x : X) : ℝ :=
  if x ∈ V then (p / q) * f x else 0

noncomputable def subsetWeight {X : Type} [DecidableEq X] (p q : ℝ) (U V : Finset X) : ℝ :=
  (q / p) ^ V.card * (1 - q / p) ^ (U.card - V.card)

noncomputable def averageRestriction {X : Type} [DecidableEq X] (p q : ℝ) (U : Finset X) (f : X → ℝ) (x : X) : ℝ :=
  U.powerset.sum (fun V => subsetWeight p q U V * normalizedRestriction p q f V x)

def claim_1 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (p q : ℝ) (U : Finset X) (f : X → ℝ),
    0 < q →
    q ≤ p →
    p ≤ 1 →
    (∀ x : X, 0 ≤ f x) →
    (∀ x : X, f x ≤ associatedMeasure p U x) →
    ∀ x : X, f x = averageRestriction p q U f x

end Audit.A3450s20
