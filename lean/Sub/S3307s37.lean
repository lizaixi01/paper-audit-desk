import Audit.A3307
import Audit.A3307s37

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s37

open Filter Set MeasureTheory

theorem bohr_equiv (B : Set ℕ+) :
    Audit.A3307.bohr B true ↔ Audit.A3307s37.bohrZero B := by
  unfold Audit.A3307.bohr Audit.A3307s37.bohrZero
  constructor
  · rintro ⟨K,g,m,c,t,a,U,ha,ho,he⟩
    unfold Audit.A3307.goodOpen at ho
    exact ⟨K,g,m,c,t,a,U,ha,⟨ho.1,ho.2.2.1 rfl,ho.2.2.2⟩,he⟩
  · rintro ⟨K,g,m,c,t,a,U,ha,ho,he⟩
    unfold Audit.A3307s37.zeroNeighborhood at ho
    exact ⟨K,g,m,c,t,a,U,ha,⟨ho.1,⟨1,ho.2.1⟩,fun _ => ho.2.1,ho.2.2⟩,he⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3307.claim_37 ↔ Audit.A3307s37.claim_1 := by
  constructor
  · intro h F hF f hf e he
    obtain ⟨B,hB,hret⟩ := h F hF f hf e he
    exact ⟨B,(bohr_equiv B).mp hB,hret⟩
  · intro h F hF f hf e he
    obtain ⟨B,hB,hret⟩ := h F hF f hf e he
    exact ⟨B,(bohr_equiv B).mpr hB,hret⟩

end Sub.S3307s37
