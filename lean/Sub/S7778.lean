import Mathlib
import Audit.A7033

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7778

theorem refute_claim_2 : ¬ Audit.A7033.claim_2 := by
  classical
  intro h
  have h3 := h 3 (by norm_num)
  have hrhs : Nat.choose 3 2 - 3 + 1 = 1 := by decide
  rw [hrhs] at h3
  have hlow : (2 : ℕ∞) ≤ Audit.A7033.tMin 3 3 4 := by
    rw [Audit.A7033.tMin]
    refine le_iInf fun G => le_iInf fun hG => le_iInf fun _ => ?_
    have hcard : Nat.card ↑G.edgeSet = G.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
    have h2 : 2 ≤ G.edgeFinset.card := by
      have h := hG.card_vert_le_card_edgeSet_add_one (V := Fin 3)
      have h3 : Nat.card (Fin 3) = 3 := by simp
      rw [h3, hcard] at h
      omega
    exact_mod_cast h2
  have h12 : (1 : ℕ∞) < 2 := by norm_num
  exact (not_le_of_gt (lt_of_lt_of_le h12 hlow)) h3

theorem refute_claim_6 : ¬ Audit.A7033.claim_6 := by
  classical
  intro h
  have h0 := h 0 0 (by norm_num) (by norm_num)
  have htop : Audit.A7033.tMin 0 3 0 = ⊤ := by
    refine le_antisymm le_top ?_
    rw [Audit.A7033.tMin]
    refine le_iInf fun G => le_iInf fun hG => ?_
    obtain ⟨v⟩ := hG.nonempty
    exact v.elim0
  rw [htop] at h0
  simp at h0

end Sub.S7778
