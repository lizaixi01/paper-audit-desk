import Audit.A3422
import Audit.A3422s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3422s9

open scoped FirstOrder

theorem homogeneous_iff (L : FirstOrder.Language.{0,0})
    (hr : ∀ n, IsEmpty (L.Functions n)) (D : Type) [L.Structure D] :
    Audit.A3422.IsHomogeneousC L (fun n _ => hr n) D ↔ Audit.A3422s9.homogeneous L hr D := by
  constructor
  · intro h A B e
    exact h A B (fun c => (hr 0).elim c) (fun c => (hr 0).elim c) e
  · intro h A B hA hB e
    exact h A B e

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3422.claim_9 ↔ Audit.A3422s9.claim_1 := by
  constructor
  · intro h T L hT hL D _ _ _ hred hord hhom hram
    exact h T L hT hL D hred hord ((homogeneous_iff L hL.1 D).mpr hhom) hram
  · intro h T L hT hL D _ _ _ hred hord hhom hram
    exact h T L hT hL D hred hord ((homogeneous_iff L hL.1 D).mp hhom) hram

end Sub.S3422s9
