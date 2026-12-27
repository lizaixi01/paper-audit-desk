import Mathlib
import Audit.A2765
import Audit.A2765s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2765s2

open Audit.A2765s2 SimpleGraph
open scoped Classical

theorem same_count {n : ℕ} (G : SimpleGraph (Fin n)) : edgeCount G = G.edgeFinset.card := by
  unfold edgeCount
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

theorem same_copy {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℕ) :
    containsBalancedCompletePartite G a b ↔ (completeEquipartiteGraph a b).IsContained G := by
  rw [isContained_iff_exists_le_comap]
  constructor
  · rintro ⟨f,hf,h⟩
    refine ⟨⟨f,hf⟩,?_⟩
    intro u v ha
    exact h u v (completeEquipartiteGraph_adj.mp ha)
  · rintro ⟨f,h⟩
    exact ⟨f,f.injective,fun _ _ hne => h (completeEquipartiteGraph_adj.mpr hne)⟩

theorem solution : Audit.A2765.claim_2 ↔ Audit.A2765s2.claim_1 := by
  simp only [Audit.A2765.claim_2, Audit.A2765s2.claim_1, same_count, same_copy]
  rfl

end Sub.S2765s2
