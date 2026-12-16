import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5111s4

def coerciveOnSeq {E : Type} [NormedAddCommGroup E] (K : Set E) (g : E → ℝ) : Prop :=
  ∀ u : ℕ → E, (∀ n, u n ∈ K) →
    Filter.Tendsto (fun n => ‖u n‖) Filter.atTop Filter.atTop →
    Filter.Tendsto (fun n => g (u n)) Filter.atTop Filter.atTop

def claim_1 : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) →
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F) →
    ∀ (A : Set E) (B : Set F) (f : E → F → ℝ),
    A.Nonempty → Convex ℝ A → B.Nonempty → Convex ℝ B →
    (∀ b ∈ B, ConvexOn ℝ A (fun a => f a b) ∧ LowerSemicontinuousOn (fun a => f a b) A) →
    (∀ a ∈ A, ConcaveOn ℝ B (f a) ∧ UpperSemicontinuousOn (f a) B) →
    (∃ a₀ ∈ A, ∃ b₀ ∈ B, coerciveOnSeq A (fun a => f a b₀) ∧
        coerciveOnSeq B (fun b => -f a₀ b)) →
    let hi := fun a => ⨆ b : ↥B, (f a b : EReal)
    let lo := fun b => ⨅ a : ↥A, (f a b : EReal)
    ∃ x ∈ A, ∃ y ∈ B, (∀ a ∈ A, f x y ≤ f a y) ∧ (∀ b ∈ B, f x b ≤ f x y) ∧
      IsLeast (hi '' A) (f x y : EReal) ∧ IsGreatest (lo '' B) (f x y : EReal)

end Audit.A5111s4
