import Audit.A3450
import Audit.A3450s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s21

open MeasureTheory

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3450.claim_21 ↔ Audit.A3450s21.claim_1 := by
  unfold Audit.A3450.claim_21 Audit.A3450s21.claim_1
  constructor
  · intro h X Ω hX hΩ P hP m κ g hg hi
    exact (h m X Ω P (fun i x => ∫ ω, g i ω x ∂P) g hg hi (fun _ _ => rfl) κ).symm
  · intro h m X Ω hX hΩ P hP f g hg hi hf κ
    have he : f = fun i x => ∫ ω, g i ω x ∂P := funext fun i => funext (hf i)
    rw [he]
    exact (h X Ω P m κ g hg hi).symm

end Sub.S3450s21
