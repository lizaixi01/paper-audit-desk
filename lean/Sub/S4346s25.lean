import Mathlib
import Audit.A4346
import Audit.A4346s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4346s25

set_option maxHeartbeats 100000 in
theorem countMissing {n : ℕ} (A : Finset (Fin n)) (F : Finset (Finset (Fin n))) :
    (Audit.A4346.shadowDown A \ F).card =
      (A.filter (fun i => A.erase i ∉ F)).card := by
  classical
  have eq : Audit.A4346.shadowDown A \ F =
      (A.filter (fun i => A.erase i ∉ F)).image (fun i => A.erase i) := by
    ext B
    unfold Audit.A4346.shadowDown
    rw [Finset.mem_sdiff, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,hF⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨hi,hF⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,(Finset.mem_filter.mp hi).1,rfl⟩,(Finset.mem_filter.mp hi).2⟩
  rw [eq]
  apply Finset.card_image_of_injOn
  exact A.erase_injOn.mono (fun i hi => (Finset.mem_filter.mp hi).1)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4346.claim_25 ↔ Audit.A4346s25.claim_1 := by
  unfold Audit.A4346.claim_25 Audit.A4346s25.claim_1 Audit.A4346.Rare Audit.A4346.freq
  constructor
  · intro h n hn F hcard hlocal
    apply h n hn F _ hcard
    intro A hA
    rw [countMissing]
    exact hlocal A hA
  · intro h n hn F hlocal hcard
    apply h n hn F hcard
    intro A hA
    rw [← countMissing A F]
    exact hlocal A hA

end Sub.S4346s25
