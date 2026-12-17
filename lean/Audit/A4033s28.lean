import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4033s28

-- Theorem 11, first branch after relabeling (x,y) = (2,1).
-- The restricted shifts stop at a common fixed point for j ≥ 2.
-- Shifted in the last sentence is read literally as defined in §2.
def claim_1 : Prop :=
  let shift := fun (i j : ℕ) (𝓐 : Finset (Finset ℕ)) =>
    𝓐.image fun A =>
      let B := if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A
      if B ∈ 𝓐 then A else B
  ∀ (n r : ℕ), 2 ≤ r → 2 * r < n →
    ∀ (𝓕 : Finset (Finset ℕ)),
      (∀ A ∈ 𝓕, A ⊆ Finset.Icc 1 n ∧ A.card = r) →
      (∀ A ∈ 𝓕, ∀ B ∈ 𝓕, (A ∩ B).Nonempty) →
      (∀ x ∈ Finset.Icc 1 n, ∃ A ∈ 𝓕, x ∉ A) →
      (∀ A ∈ shift 2 1 𝓕, 1 ∈ A) →
      ∀ (steps : List (ℕ × ℕ)),
        (∀ p ∈ steps, 2 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ n) →
        let 𝓕' := steps.foldl (fun 𝓐 p => shift p.1 p.2 𝓐) 𝓕
        (∀ i j : ℕ, 2 ≤ j → j < i → i ≤ n → shift i j 𝓕' = 𝓕') →
        ∀ i j : ℕ, 1 ≤ j → j < i → i ≤ n → shift i j 𝓕' = 𝓕'

end Audit.A4033s28
