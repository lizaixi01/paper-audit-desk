import Mathlib
import Audit.A3887
import Audit.A3887s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3887s3

open SimpleGraph Classical Audit.A3887s3

theorem deg_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    vertexDegree G v = G.degree v := by
  change Nat.card ↑(G.neighborSet v) = _
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

theorem triangles_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    triangleCount n G = (G.cliqueFinset 3).card := by
  have e : {s : Finset (Fin n) // s.card = 3 ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v}
      ≃ ↑(G.cliqueFinset 3) := by
    apply Equiv.subtypeEquivRight
    intro s
    rw [mem_cliqueFinset_iff, G.isNClique_iff]
    exact ⟨fun ⟨hs,h⟩ => ⟨fun {u} hu {v} hv hne => h u hu v hv hne, hs⟩,
      fun ⟨h,hs⟩ => ⟨hs,fun _ hu _ hv hne => h hu hv hne⟩⟩
  unfold triangleCount
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem solution : Audit.A3887.claim_3 ↔ Audit.A3887s3.claim_1 := by
  constructor
  · intro h n d q r hn hd eqn _ hr G deg
    have hd1 : 0 < d + 1 := Nat.succ_pos d
    obtain ⟨hq,hm⟩ : n / (d+1) = q ∧ n % (d+1) = r :=
      (Nat.div_mod_unique hd1).mpr ⟨by rw [Nat.mul_comm, Nat.add_comm]; exact eqn.symm, by omega⟩
    have hdeg : ∀ v, G.degree v ≤ d := fun v => (deg_eq G v) ▸ deg v
    have b := h n d hn hd G hdeg
    rwa [triangles_eq, ← hq, ← hm]
  · intro h n d hn hd G _ deg
    rw [← triangles_eq]
    apply h n d (n / (d+1)) (n % (d+1)) hn hd
    · rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
    · exact Nat.zero_le _
    · exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos d))
    · intro v
      rw [deg_eq]
      exact deg v

end Sub.S3887s3
