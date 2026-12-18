import Audit.A3526
import Audit.A3526s49

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s49

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3526.claim_49 ↔ Audit.A3526s49.claim_1 := by
  unfold Audit.A3526.claim_49 Audit.A3526s49.claim_1
  constructor
  · intro h k d x hk hd hx hxk
    obtain ⟨ε₀,hε₀,hrest⟩ := h k d x hk hd hx hxk
    refine ⟨ε₀,hε₀,?_⟩
    intro ε hε hlim η hη
    obtain ⟨n₀,hn₀⟩ := hrest ε hε hlim η hη
    refine ⟨n₀,?_⟩
    intro n hn F hF hdeg
    obtain ⟨R,h0,h1,h2,h3,h4,h5⟩ := hn₀ n hn F hF hdeg
    exact ⟨R,h1,h0,h3,h2,h4,h5⟩
  · intro h k d x hk hd hx hxk
    obtain ⟨ε₀,hε₀,hrest⟩ := h k d x hk hd hx hxk
    refine ⟨ε₀,hε₀,?_⟩
    intro ε hε hlim η hη
    obtain ⟨n₀,hn₀⟩ := hrest ε hε hlim η hη
    refine ⟨n₀,?_⟩
    intro n hn F hF hdeg
    obtain ⟨R,h1,h0,h3,h2,h4,h5⟩ := hn₀ n hn F hF hdeg
    exact ⟨R,h0,h1,h2,h3,h4,h5⟩

end Sub.S3526s49
