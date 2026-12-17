import Mathlib
import Audit.A4123
import Audit.A4123s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6352

theorem solution : Audit.A4123.claim_17 ↔ Audit.A4123s17.claim_1 := by
  constructor
  · intro h n k q t hq hqk hn ht F hsub hne hcr
    have hmulti : Audit.A4123.qMulti5 n q (fun _ => k) F := ⟨hsub, hne, hcr⟩
    have hres := h n k q t hq hqk (by omega) ht F hmulti
    unfold Audit.A4123.qForbid5 at hres
    rwa [← Nat.add_sub_assoc (by omega : 1 ≤ t)] at hres
  · intro h n k q t hq hqk hn ht A hmulti
    obtain ⟨hsub, hne, hcr⟩ := hmulti
    have hres := h n k q t hq hqk (by omega) ht A hsub hne hcr
    unfold Audit.A4123.qForbid5
    rwa [← Nat.add_sub_assoc (by omega : 1 ≤ t)]

end Sub.S6352
