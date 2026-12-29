import Mathlib
import Audit.A3450
import Audit.A3450s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s16

open Finset Audit.A3450 Audit.A3450s16
universe u

private noncomputable def mass (n : ℕ) (p δ : ℝ) (i : ℕ) : ℝ :=
  if |(i : ℝ) - p * (n : ℝ)| ≥ δ * p * (n : ℝ) then p ^ i * (1 - p) ^ (n - i) else 0

private noncomputable def prob (n : ℕ) (p δ : ℝ) : ℝ :=
  ∑ i ∈ range (n+1), n.choose i • mass n p δ i

private theorem massOn {α : Type*} [DecidableEq α] (X : Finset α) (p δ : ℝ) :
    (∑ A ∈ X.powerset, if |(A.card : ℝ) - p * (X.card : ℝ)| ≥ δ * p * (X.card : ℝ)
      then bernoulliSubsetProbability X p A else 0) = prob X.card p δ := by
  exact sum_powerset_apply_card (mass X.card p δ)

private theorem massFull (X : Type) [Fintype X] [DecidableEq X] (p δ : ℝ) :
    binomProb p (fun U : Finset X =>
        δ * p * (Fintype.card X : ℝ) ≤ |(U.card : ℝ) - p * (Fintype.card X : ℝ)|) =
    prob (Fintype.card X) p δ := by
  unfold binomProb prob
  have h := sum_powerset_apply_card (x := (univ : Finset X)) (mass (Fintype.card X) p δ)
  rw [powerset_univ, card_univ] at h
  rw [← h]
  apply sum_congr rfl
  intro s _
  unfold mass
  split_ifs <;> rfl

theorem solution : Audit.A3450.claim_16 ↔ Audit.A3450s16.claim_1.{u} := by
  constructor
  · intro h α _ X p δ hp hp' hd hd'
    rw [massOn]
    have H := h (Fin X.card) p δ hp hp' hd hd'
    rw [massFull, Fintype.card_fin] at H
    simpa only [neg_div] using H
  · intro h X _ _ p δ hp hp' hd hd'
    rw [massFull]
    have H := h (univ : Finset (ULift.{u} X)) p δ hp hp' hd hd'
    rw [massOn, card_univ, Fintype.card_congr Equiv.ulift] at H
    simpa only [neg_div] using H

end Sub.S3450s16
