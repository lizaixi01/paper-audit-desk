import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s12

def claim_1 : Prop :=
  ∀ (k r : ℕ), 0 < k → 0 < r →
  ∀ (β : ℝ), 0 < β →
  ∀ (X : Type) [Fintype X] [DecidableEq X],
  ∀ (S : Finset {s : Fin k → X // Function.Injective s}),
    S.Nonempty →
    (∀ (c : X → Fin r),
      β * (S.card : ℝ) ≤
        ((S.filter (fun s => ∀ i j : Fin k, c (s.1 i) = c (s.1 j))).card : ℝ)) →
    ∀ (g : Fin r → X → ℝ),
      (∀ i x, 0 ≤ g i x ∧ g i x ≤ 1) →
      (∀ x, ∑ i : Fin r, g i x = 1) →
      β ≤
        (∑ s ∈ S, ∑ i : Fin r, ∏ j : Fin k, g i (s.1 j)) / (S.card : ℝ)

end Audit.A3450s12
