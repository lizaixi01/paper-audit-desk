import Mathlib
import Audit.A4346
import Audit.A4346s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7510

open Finset

theorem missingBelow {n : ℕ} (A : Finset (Fin n)) (F : Finset (Finset (Fin n))) :
    (Audit.A4346.shadowDown A \ F).card =
      (A.filter (fun i => A.erase i ∉ F)).card := by
  let D := A.filter (fun i => A.erase i ∉ F)
  have he : Audit.A4346.shadowDown A \ F = D.image (fun i => A.erase i) := by
    ext B
    simp only [Audit.A4346.shadowDown, mem_sdiff, mem_image, D, mem_filter]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, h⟩
      exact ⟨i, ⟨hi, h⟩, rfl⟩
    · rintro ⟨i, ⟨hi, h⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, h⟩
  rw [he]
  apply card_image_of_injOn
  intro i hi j hj hij
  by_contra hne
  have h : i ∈ A.erase j := mem_erase.mpr ⟨hne, (mem_filter.mp hi).1⟩
  change A.erase i = A.erase j at hij
  rw [← hij] at h
  exact notMem_erase _ _ h

theorem solution : Audit.A4346.claim_25 ↔ Audit.A4346s25.claim_1 := by
  constructor
  · intro h n hn F card bound
    apply h n hn F _ card
    intro A hA
    rw [missingBelow]
    exact bound A hA
  · intro h n hn F bound card
    apply h n hn F card
    intro A hA
    rw [← missingBelow]
    exact bound A hA

end Sub.S7510
