import Mathlib
import Audit.A3619
import Audit.A3619s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3619s4

open Audit.A3619

theorem solution : Audit.A3619.claim_4 ↔ Audit.A3619s4.claim_1 := by
  constructor
  · intro h n m hm X _ hc hv b d hd hb x hx
    have H := h n m hm X x b d hc hv hx hd (fun z hz => Set.mem_iInter.mp (hb z hz))
    simpa only [avg, svec, eps, one_div] using H
  · intro h n m hm X x b d hc hv hx hd hb
    have H := h n m hm X (fun i => ⟨x i, hx i⟩) hc hv b d hd
      (fun z hz => Set.mem_iInter.mpr (hb z hz)) x hx
    simpa only [avg, svec, eps, one_div] using H

end Sub.S3619s4
