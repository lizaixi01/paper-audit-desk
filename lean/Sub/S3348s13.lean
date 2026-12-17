import Mathlib
import Audit.A3348
import Audit.A3348s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s13

open Finset

private theorem counts_agree {F : Type} [Field F] [DecidableEq F]
    (D : Finset F) (b : F) (j : ℕ) :
    Audit.A3348.numS j b D = Audit.A3348s13.countOfSum D b j := by
  unfold Audit.A3348.numS Audit.A3348s13.countOfSum
  rw [← Fintype.card_coe (Audit.A3348.subsetsS j b D), ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro U
  change U ∈ Audit.A3348.subsetsS j b D ↔ _
  unfold Audit.A3348.subsetsS
  rw [Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

private theorem unimodal_agrees (f : ℕ → ℕ) (n : ℕ) :
    Audit.A3348.unimS n f ↔ Audit.A3348s13.risesThenFalls f n := by
  constructor
  · intro ⟨m,hm,hn,hup,hdown⟩
    refine ⟨m,⟨hm,hn⟩,?_,?_⟩
    · apply monotoneOn_of_le_succ Set.ordConnected_Icc
      intro i _ hi hj
      exact hup i hi.1 (Nat.lt_of_succ_le hj.2)
    · apply antitoneOn_of_succ_le Set.ordConnected_Icc
      intro i _ hi hj
      exact hdown i hi.1 (Nat.lt_of_succ_le hj.2)
  · intro ⟨m,⟨hm,hn⟩,hup,hdown⟩
    refine ⟨m,hm,hn,?_,?_⟩
    · intro i hlow hhi
      have hs := Nat.succ_le_of_lt hhi
      exact hup ⟨hlow,le_of_lt hhi⟩ ⟨le_trans hlow (Nat.le_succ _),hs⟩ (Nat.le_succ _)
    · intro i hlow hhi
      have hs := Nat.succ_le_of_lt hhi
      exact hdown ⟨hlow,le_of_lt hhi⟩ ⟨le_trans hlow (Nat.le_succ _),hs⟩ (Nat.le_succ _)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3348.claim_13 ↔ Audit.A3348s13.claim_1 := by
  unfold Audit.A3348.claim_13 Audit.A3348s13.claim_1
  have h {F : Type} [Field F] [DecidableEq F] [Fintype F] (b : F) :
      Audit.A3348.unimS (Fintype.card F - 1) (fun j => Audit.A3348.numS j b (Audit.A3348.nzS F)) ↔
      Audit.A3348s13.risesThenFalls (Audit.A3348s13.countOfSum (univ.erase 0 : Finset F) b) (univ.erase 0 : Finset F).card := by
    have hs : (univ.erase 0 : Finset F).card = (Fintype.card F - 1) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
    rw [unimodal_agrees, hs]
    have hc : (fun j => Audit.A3348.numS j b (Audit.A3348.nzS F)) =
        Audit.A3348s13.countOfSum (univ.erase 0 : Finset F) b := by
      funext j
      exact counts_agree (univ.erase 0 : Finset F) b j
    rw [hc]
  exact ⟨fun first F _ _ _ b => (h b).mp (first F b), fun second F _ _ _ b => (h b).mpr (second F b)⟩

end Sub.S3348s13
