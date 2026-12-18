import Audit.A3424
import Audit.A3424s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3424s15

theorem leader_iff (q m a : ℕ) :
    Audit.A3424.isCosetLeader q m a ↔ Audit.A3424s15.cosetMinimum q m a := by
  unfold Audit.A3424.isCosetLeader Audit.A3424s15.cosetMinimum Audit.A3424.qCoset
  constructor
  · rintro ⟨ha,h⟩
    exact ⟨ha,fun j hj => h _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩)⟩
  · rintro ⟨ha,h⟩
    refine ⟨ha,?_⟩
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    exact h j (Finset.mem_range.mp hj)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3424.claim_15 ↔ Audit.A3424s15.claim_1 := by
  unfold Audit.A3424.claim_15 Audit.A3424s15.claim_1 Audit.A3424.delta2 Audit.A3424.delta3
  constructor
  · intro h q m hq hm
    obtain ⟨h3,hlt,hmax,he⟩ := h q m hq hm
    rw [Int.abs_natCast] at he
    exact ⟨(leader_iff _ _ _).mp h3,hlt,fun x hx hx' => hmax x ((leader_iff _ _ _).mpr hx) hx',
      Int.ofNat_inj.mp he⟩
  · intro h q m hq hm
    obtain ⟨h3,hlt,hmax,he⟩ := h q m hq hm
    refine ⟨(leader_iff _ _ _).mpr h3,hlt,fun x hx hx' => hmax x ((leader_iff _ _ _).mp hx) hx',?_⟩
    rw [Int.abs_natCast,he]

end Sub.S3424s15
