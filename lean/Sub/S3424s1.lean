import Audit.A3424
import Audit.A3424s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3424s1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3424.claim_1 ↔ Audit.A3424s1.claim_1 := by
  unfold Audit.A3424.claim_1 Audit.A3424s1.claim_1
  constructor
  · intro h q m δ δ' hm h1 h2 h3 h4 hne hcos F K _ _ _ _ _ α hf hk hα c
    have he := h q m δ δ' hm h1 h2 h3 h4 hne hcos F K α hf hk hα
    change c ∈ Audit.A3424.bchCode F α (q^m-1) δ ↔
      c ∈ Audit.A3424.bchCode F α (q^m-1) δ'
    rw [he]
  · intro h q m δ δ' hm h1 h2 h3 h4 hne hcos F K _ _ _ _ _ α hf hk hα
    ext c
    exact h q m δ δ' hm h1 h2 h3 h4 hne hcos F K α hf hk hα c

end Sub.S3424s1
