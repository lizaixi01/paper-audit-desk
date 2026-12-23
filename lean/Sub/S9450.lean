import Mathlib
import Audit.A9039

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9450

open Audit.A9039

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have h2 := (h 0 ⊥).2
  have hc : ∀ inst : Fintype (⊥ : SimpleGraph (Fin 0)).edgeSet,
      (@SimpleGraph.edgeFinset (Fin 0) ⊥ inst).card = 0 := by
    intro inst
    simp [SimpleGraph.edgeFinset]
  rw [hc] at h2
  norm_num at h2

end Sub.S9450
