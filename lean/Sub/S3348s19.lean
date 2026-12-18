import Mathlib
import Audit.A3348
import Audit.A3348s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s19

open Finset

private noncomputable def countForm {F : Type} [Field F] (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  Nat.card {s : Finset F // s ⊆ D ∧ s.card = k ∧ ∑ x ∈ s, x = b}

set_option maxHeartbeats 100000 in
private theorem counts_agree (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    (Audit.A3348.numS (F := F)) = countForm := by
  funext k b D
  let solutions := (D.powersetCard k).filter (fun s => ∑ x ∈ s, x = b)
  change solutions.card = Nat.card {s : Finset F // s ⊆ D ∧ s.card = k ∧ ∑ x ∈ s, x = b}
  calc
    solutions.card = Nat.card {s : Finset F // s ∈ solutions} :=
      ((Nat.card_eq_fintype_card (α := {s : Finset F // s ∈ solutions})).trans (Fintype.card_coe solutions)).symm
    _ = _ := Nat.card_congr (Equiv.subtypeEquivRight (fun s => by
      unfold solutions
      rw [Finset.mem_filter, Finset.mem_powersetCard, and_assoc]))

private def withCounts (F : Type) [Field F] [Fintype F] [DecidableEq F] (q : ℕ)
    (counts : ℕ → F → Finset F → ℕ) : Prop :=
  let D : Finset F := univ.erase 0
  let Z : ℕ := counts 3 0 D
  let O : ℕ := counts 3 1 D
  (q : ℤ) * Z = ((q - 1).choose 3 : ℤ) + ((q : ℤ) - 1) * ((q / 2 : ℕ) - 1 : ℤ) ∧
  (6 : ℤ) * Z = ((q : ℤ) - 1) * ((q : ℤ) - 2) ∧ 0 < Z ∧
  (q : ℤ) * O = ((q - 1).choose 3 : ℤ) - ((q / 2 : ℕ) - 1 : ℤ) ∧
  (6 : ℤ) * O = ((q : ℤ) - 2) * ((q : ℤ) - 4) ∧ 0 < O

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3348.claim_19 ↔ Audit.A3348s19.claim_1 := by
  unfold Audit.A3348.claim_19 Audit.A3348s19.claim_1
  constructor
  · intro first F q _ _ _ _ hq hn
    subst q
    change withCounts F (Fintype.card F) countForm
    exact Eq.mp (congrArg (withCounts F (Fintype.card F)) (counts_agree F)) (first F hn)
  · intro second F _ _ _ _ hn
    change withCounts F (Fintype.card F) Audit.A3348.numS
    exact Eq.mpr (congrArg (withCounts F (Fintype.card F)) (counts_agree F))
      (second F (Fintype.card F) rfl hn)

end Sub.S3348s19
