import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5117s12

open Finset

/-- Finite set partitions into exactly p nonempty blocks. -/
noncomputable def partitionsOf {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) (p : ℕ) : Finset (Finset (Finset α)) := by
  classical
  exact Finset.univ.filter (fun P =>
    P.card = p ∧ (∀ B ∈ P, B.Nonempty ∧ B ⊆ s) ∧
      ∀ x ∈ s, ∃! B, B ∈ P ∧ x ∈ B)

/-- Appendix 4.1's factor for the contribution of r groups: summing over
partitions of q block-weights into r groups gives the binomial factor and
the total weight to power q-r. -/
def claim_1 : Prop :=
  ∀ (q r : ℕ) (x : Fin q → ℝ), 1 ≤ r → r ≤ q →
    (∑ P ∈ partitionsOf (Finset.univ : Finset (Fin q)) r,
      ∏ B ∈ P, (∑ i ∈ B, x i) ^ (B.card - 1)) =
      (Nat.choose (q - 1) (r - 1) : ℝ) *
        (∑ i : Fin q, x i) ^ (q - r)

end Audit.A5117s12
