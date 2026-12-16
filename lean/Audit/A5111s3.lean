import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5111s3

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
  ∀ (E : Fin n → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)],
    (∀ i, Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (E i))) →
    ∀ (K : ∀ i, Set (E i)) (f : Fin n → (∀ i, E i) → ℝ),
    (∀ i, (K i).Nonempty ∧ Convex ℝ (K i)) →
    let X := Set.pi Set.univ K
    let W := toWeakSpace ℝ (∀ i, E i)
    (∀ i, ∀ p ∈ X, ConvexOn ℝ (K i) (fun t => f i (Function.update p i t))) →
    (∀ i, ContinuousOn (fun w => f i (W.symm w)) (W '' X)) →
    (∃ p₀ ∈ X, ∃ R : ℝ, ∀ q ∈ X,
       (∑ i, (f i q - f i (Function.update q i (p₀ i)))) ≤ 0 →
       Real.sqrt (∑ i, ‖q i‖ ^ 2) ≤ R) →
    ∃ q ∈ X, ∀ i, ∀ t ∈ K i, f i q ≤ f i (Function.update q i t)

end Audit.A5111s3
