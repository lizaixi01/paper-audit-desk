import Audit.A3757
import Audit.A3757s66

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3757s66

theorem step_eq :
    Audit.A3757.legalPeel = Audit.A3757s66.step := by
  rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3757.claim_66 ↔ Audit.A3757s66.claim_1 := by
  unfold Audit.A3757.claim_66 Audit.A3757s66.claim_1
  rw [step_eq]
  constructor
  · intro h
    exact ⟨fun x y hs => (h x).2 y hs,fun x => by
      obtain ⟨y,hy,hend⟩ := (h x).1
      exact ⟨y,hend,hy⟩⟩
  · rintro ⟨hs,he⟩ x
    obtain ⟨y,hend,hy⟩ := he x
    exact ⟨⟨y,hy,hend⟩,fun z hz => hs x z hz⟩

end Sub.S3757s66
