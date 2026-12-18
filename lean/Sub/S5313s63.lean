import Audit.A5313
import Audit.A5313s63

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5313s63

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5313.claim_63 ↔ Audit.A5313s63.claim_1 := by
  unfold Audit.A5313.claim_63 Audit.A5313s63.claim_1
    Audit.A5313.ConjF Audit.A5313.Rise Audit.A5313.CommOp Audit.A5313.NegF
    Audit.A5313.TripleEq Audit.A5313s63.fuzzyConjunction Audit.A5313s63.fuzzyNegation
  constructor
  · intro h C ⟨hy,hx,h00,h01,h10,h11⟩ hc ⟨hm,n0,n1⟩ hn
    exact h C ⟨⟨hx,hy⟩,h11,h00,h10,h01⟩ hc ⟨n0,n1,hm⟩ hn
  · intro h C ⟨⟨hx,hy⟩,h11,h00,h10,h01⟩ hc ⟨n0,n1,hm⟩ hn
    exact h C ⟨hy,hx,h00,h01,h10,h11⟩ hc ⟨hm,n0,n1⟩ hn

end Sub.S5313s63
