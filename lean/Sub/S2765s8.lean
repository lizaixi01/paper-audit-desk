import Mathlib
import Audit.A2765
import Audit.A2765s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2765s8

open Audit.A2765s8 SimpleGraph
open scoped Classical

theorem cc_eq {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) :
    cliqueCount G r = (G.cliqueFinset r).card := by
  have eq : {S : Finset (Fin n) | S.card = r ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v}
      = (G.cliqueFinset r : Set (Finset (Fin n))) := by
    ext S
    simp only [Set.mem_setOf_eq,Finset.mem_coe,mem_cliqueFinset_iff,G.isNClique_iff,G.isClique_iff]
    exact ⟨fun h => ⟨fun u hu v hv => h.2 u hu v hv,h.1⟩,
      fun h => ⟨h.2,fun _ hu _ hv => h.1 hu hv⟩⟩
  unfold cliqueCount
  rw [eq, Set.ncard_coe_finset]

theorem solution : Audit.A2765.claim_8 ↔ Audit.A2765s8.claim_1 := by
  constructor
  · intro h s t n G hs ht hn hc
    simp only [cc_eq] at hc ⊢
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    simpa using h n s t hs ht hn G hc
  · intro h n s t hs ht hn G hc
    have eq := h s t n G hs ht hn (by rwa [cc_eq])
    have casted := (Rat.cast_le (K:=ℝ)).mpr eq
    simp only [cc_eq] at casted
    push_cast at casted
    simpa using casted

end Sub.S2765s8
