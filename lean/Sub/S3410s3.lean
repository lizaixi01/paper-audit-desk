import Mathlib
import Audit.A3410
import Audit.A3410s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3410s3

theorem solution : Audit.A3410.claim_3 ↔ Audit.A3410s3.claim_1 := by
  have he : Audit.A3410.vecE1 (2 * 3 + 2) = Audit.A3410s3.unitV := by
    ext i
    fin_cases i <;> simp [Audit.A3410.vecE1, Audit.A3410s3.unitV, EuclideanSpace.single]
  have hz : ∀ z : ℂ, Audit.A3410.vecEmb (2 * 3 + 2) z = Audit.A3410s3.zvec z := by
    intro z
    ext i
    fin_cases i <;> simp [Audit.A3410.vecEmb, Audit.A3410s3.zvec, EuclideanSpace.single]
  have hfun : ∀ z : ℂ, Audit.A3410.f2Graphical 3 z = Audit.A3410s3.fz3 z := by
    intro z
    unfold Audit.A3410.f2Graphical Audit.A3410s3.fz3
    rw [he, hz z]
  constructor
  · intro h z hz0 hz1
    have hh := h z hz0 hz1
    rw [← hfun z]
    exact hh
  · intro h z hz0 hz1
    have hh := h z hz0 hz1
    rw [hfun z]
    exact hh

end Sub.S3410s3
