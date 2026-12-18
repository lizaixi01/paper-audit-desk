import Audit.A3825
import Audit.A3825s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3825s8

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3825.claim_8 ↔ Audit.A3825s8.claim_1 := by
  unfold Audit.A3825.claim_8 Audit.A3825.shannonConstrainedReversePrinted Audit.A3825s8.claim_1
  constructor
  · intro h a b ha hb K q hK hr hq p hp
    let N : Audit.A3825.ShannonDMC a b := ⟨K,hK,hr⟩
    obtain ⟨R,ms,μ,hμ,S,hExact,hTail⟩ := h a b ha hb N q hq p hp
    letI := ms
    exact ⟨R,ms,μ,hμ,(fun n => (S n).encode),(fun n => (S n).decode),
      (fun n => (S n).code_measurable),(fun n => (S n).output_measurable),
      (fun n => hExact n),hTail⟩
  · intro h a b ha hb N q hq p hp
    obtain ⟨R,ms,μ,hμ,enc,dec,hm,ho,hExact,hTail⟩ :=
      h a b ha hb N.entry q N.nonnegative N.row_sum hq p hp
    letI := ms
    let S : (n : ℕ) → Audit.A3825.ShannonSimulation a b n R :=
      fun n => ⟨enc n,dec n,hm n,ho n⟩
    exact ⟨R,ms,μ,hμ,S,(fun n => hExact n),hTail⟩

end Sub.S3825s8
