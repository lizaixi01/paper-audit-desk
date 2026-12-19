import Audit.A3348
import Audit.A3348s85

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s85

open Polynomial Finset

theorem distance_eq {F : Type} [Field F] [DecidableEq F] [Fintype F]
    (D : Finset F) (k : ℕ) (u : D → F) :
    Audit.A3348.distRS D k u = Audit.A3348s85.distanceToCode D k u := by
  unfold Audit.A3348.distRS Audit.A3348.inRS Audit.A3348s85.distanceToCode
  congr 1
  ext j
  constructor
  · rintro ⟨v,⟨g,hg,he⟩,hv⟩
    subst v
    exact ⟨g,hg,hv⟩
  · rintro ⟨g,hg,hv⟩
    exact ⟨Audit.A3348.evalRS D g,⟨g,hg,rfl⟩,hv⟩

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A3348.claim_85 ↔ Audit.A3348s85.claim_1 := by
  unfold Audit.A3348.claim_85 Audit.A3348s85.claim_1 Audit.A3348.deepRS
  constructor
  · intro h F _ _ _ D k u hD hd
    rw [← distance_eq]
    exact h F D k u hD.2.2.1 hD.2.1 hD.1 hD.2.2.2.1 hD.2.2.2.2 hd
  · intro h F _ _ _ D k u hD hl hq hk hk' hd
    rw [distance_eq]
    exact h F D k u ⟨hq,hl,hD,hk,hk'⟩ hd

end Sub.S3348s85
