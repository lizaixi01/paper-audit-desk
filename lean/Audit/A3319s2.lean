import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3319s2

def generalPosition (X : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X,
    p ≠ q → p ≠ r → q ≠ r →
    ¬ Collinear ℝ ({p, q, r} : Set (ℝ × ℝ))

def convexPosition (X : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ X, p ∉ convexHull ℝ ((X.erase p : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))

def claim_1 : Prop :=
  ∀ X : Finset (ℝ × ℝ),
    generalPosition X →
    (∀ Y : Finset (ℝ × ℝ), Y ⊆ X → Y.card = 4 → convexPosition Y) →
    convexPosition X

end Audit.A3319s2
