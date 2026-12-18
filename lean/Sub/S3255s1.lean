import Audit.A3255
import Audit.A3255s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3255s1

theorem card_degree_eq {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Nat.card (G.neighborSet v) = G.degree v := by
  rw [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3255.claim_1 ↔ Audit.A3255s1.claim_1 := by
  unfold Audit.A3255.claim_1 Audit.A3255s1.claim_1
  dsimp only
  constructor
  · intro H n hn
    have hnpos : 0 < n := lt_of_lt_of_le (by exact Nat.zero_lt_succ 5) hn
    have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hnpos
    obtain ⟨G,inst,hG,hD⟩ := H n hn
    letI := inst
    have hp : ¬ G.Preconnected := fun hc => hG ((G.connected_iff).mpr ⟨hc,hne⟩)
    constructor
    · intro hodd
      rw [if_neg hodd] at hD
      exact ⟨G,hp,fun v => (card_degree_eq G v).trans (hD v)⟩
    · intro hodd
      rw [if_pos hodd] at hD
      exact ⟨G,hp,fun v => (card_degree_eq G v).trans (hD v)⟩
  · intro H n hn
    obtain ⟨hnot,hyes⟩ := H n hn
    by_cases hodd : Odd (n/2-1) ∧ Odd n
    · obtain ⟨G,hp,hD⟩ := hyes hodd
      letI : DecidableRel G.Adj := Classical.decRel _
      refine ⟨G,inferInstance,fun h => hp h.preconnected,?_⟩
      rw [if_pos hodd]
      exact fun v => (card_degree_eq G v).symm.trans (hD v)
    · obtain ⟨G,hp,hD⟩ := hnot hodd
      letI : DecidableRel G.Adj := Classical.decRel _
      refine ⟨G,inferInstance,fun h => hp h.preconnected,?_⟩
      rw [if_neg hodd]
      exact fun v => (card_degree_eq G v).symm.trans (hD v)

end Sub.S3255s1
