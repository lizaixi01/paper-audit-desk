import Mathlib
import Audit.A2710
import Audit.A2710s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2710s19

open Audit.A2710 Audit.A2710s19

private theorem assoc (a b : ℝ) : 1/2 * (a + b) = (a+b)/2 := by ring

theorem solution : Audit.A2710.claim_19 ↔ Audit.A2710s19.claim_1 := by
  constructor
  · intro h n hn a b ha hb t e ht he
    let P : UData n := ⟨a,b,fun _ _ => 0,t,hn,ha,hb,fun _ _ => le_rfl,ht⟩
    simpa only [Uu,Us,Ut,UMass,P,max_assoc,assoc] using h n P e he
  · intro h n P e he
    simpa only [Uu,Us,Ut,UMass,max_assoc,assoc] using
      h n P.size P.a P.b P.pa P.pb P.τ e P.pt he

end Sub.S2710s19
