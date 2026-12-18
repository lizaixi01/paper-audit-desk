import Audit.A3465
import Audit.A3465s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3465s17

open Finset

theorem irregular_readback {m : ℕ} (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] :
    ((univ : Finset (Fin m)).offDiag.filter fun p => ¬ F.Adj p.1 p.2) =
      Audit.A3465s17.irregularPairs F := by
  ext p
  unfold Audit.A3465s17.irregularPairs
  rw [mem_filter, mem_filter, mem_offDiag, SimpleGraph.compl_adj]
  exact ⟨fun h => ⟨mem_univ _, h.1.2.2, h.2⟩, fun h => ⟨⟨mem_univ _, mem_univ _, h.2.1⟩, h.2.2⟩⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3465.claim_17 ↔ Audit.A3465s17.claim_1 := by
  unfold Audit.A3465.claim_17 Audit.A3465s17.claim_1
  constructor
  · intro h k hk ξ ε hξ hξ' hε hε' m hm F inst hr
    rw [one_div] at hm
    rw [← irregular_readback F] at hr
    exact h k hk ξ ε hξ hξ' hε hε' m hm F hr
  · intro h k hk ξ ε hξ hξ' hε hε' m hm F inst hr
    rw [← one_div] at hm
    rw [irregular_readback F] at hr
    exact h k hk ξ ε hξ hξ' hε hε' m hm F hr

end Sub.S3465s17
