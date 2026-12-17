import Mathlib
import Audit.A4030
import Audit.A4030s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4030s16

open Finset

private noncomputable def countForm {F : Type} [Field F] (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  Nat.card {s : Finset F // s ⊆ D ∧ s.card = k ∧ ∑ x ∈ s, x = b}

set_option maxHeartbeats 100000 in
private theorem counts_agree (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    (Audit.A4030.numS (F := F)) = countForm := by
  funext k b D
  let solutions := (D.powersetCard k).filter (fun s => ∑ x ∈ s, x = b)
  change solutions.card = Nat.card {s : Finset F // s ⊆ D ∧ s.card = k ∧ ∑ x ∈ s, x = b}
  calc
    solutions.card = Nat.card {s : Finset F // s ∈ solutions} :=
      ((Nat.card_eq_fintype_card (α := {s : Finset F // s ∈ solutions})).trans (Fintype.card_coe solutions)).symm
    _ = _ := Nat.card_congr (Equiv.subtypeEquivRight (fun s => by
      unfold solutions
      rw [Finset.mem_filter, Finset.mem_powersetCard, and_assoc]))

private def withCounts (F : Type) (p q : ℕ) (D : Finset F) (counts : ℕ → F → Finset F → ℕ) : Prop :=
  (Odd p → ∀ k : ℕ, 1 < k → k < q - 2 → ∀ b : F, 0 < counts k b D) ∧
  (p = 2 → ∀ k : ℕ, 2 < k → k < q - 3 → ∀ b : F, 0 < counts k b D)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4030.claim_16 ↔ Audit.A4030s16.claim_1 := by
  unfold Audit.A4030.claim_16 Audit.A4030s16.claim_1
  constructor
  · intro first F p q _ _ _ _ hq D hD hn
    subst q
    change withCounts F p (Fintype.card F) D countForm
    exact Eq.mp (congrArg (withCounts F p (Fintype.card F) D) (counts_agree F)) (first F p D hD hn)
  · intro second F _ _ _ p _ D hD hn
    change withCounts F p (Fintype.card F) D Audit.A4030.numS
    exact Eq.mpr (congrArg (withCounts F p (Fintype.card F) D) (counts_agree F))
      (second F p (Fintype.card F) rfl D hD hn)

end Sub.S4030s16
