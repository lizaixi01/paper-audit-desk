import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5111s1

def claim_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (X : Set E) (T : E → Set E), X.Nonempty →
    (∀ x ∈ X, (T x).Nonempty ∧ IsClosed (toWeakSpace ℝ E '' T x)) →
    ∀ x₀ ∈ X, IsCompact (toWeakSpace ℝ E '' T x₀) →
    (∀ S : Set E, S.Finite → S ⊆ X → convexHull ℝ S ⊆ ⋃ x ∈ S, T x) →
    (⋂ x ∈ X, (T x ∩ T x₀)).Nonempty ∧ (⋂ x ∈ X, T x).Nonempty

end Audit.A5111s1
