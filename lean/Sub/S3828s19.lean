import Mathlib
import Audit.A3828
import Audit.A3828s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3828s19

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3828.claim_19 ↔ Audit.A3828s19.claim_1 := by
  unfold Audit.A3828.claim_19 Audit.A3828.bsPrintedKrausCountSquare Audit.A3828s19.claim_1
  constructor
  · intro h d out hd ho N hN
    obtain ⟨m, E, hc, hmap⟩ := hN
    let K : Audit.A3828.BsChannel d out := ⟨m, E, hc⟩
    obtain ⟨K', hl, hsame⟩ := h d out hd ho K
    refine ⟨K'.count, K'.operators, hl, K'.complete, ?_⟩
    intro σ
    exact (hmap σ).trans (hsame σ).symm
  · intro h d out hd ho K
    obtain ⟨c, A, hl, hc, hmap⟩ := h d out hd ho (Audit.A3828.bsKrausApply K)
      ⟨K.count, K.operators, K.complete, fun _ => rfl⟩
    refine ⟨⟨c, A, hc⟩, hl, ?_⟩
    intro σ
    exact (hmap σ).symm

end Sub.S3828s19
