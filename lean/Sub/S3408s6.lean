import Audit.A3408
import Audit.A3408s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3408s6

private theorem intervalAgreement (eta X Y : ℝ) (P Q : ℕ → ℝ) (J : ℕ) :
    Audit.A3408.ValidIntervals eta X Y P Q J ↔
      Audit.A3408s6.admissible eta X Y P Q J := by
  constructor
  · rintro ⟨hEta,hEta6,hX,hXY,hYX,hP,hPQ,hQ,hNear,hFar,hJ,hLast,hMax⟩
    exact ⟨hEta,hEta6,hX,hXY,hYX,hP,hPQ,hQ,⟨hNear,hFar⟩,hJ,hLast,hMax⟩
  · rintro ⟨hEta,hEta6,hX,hXY,hYX,hP,hPQ,hQ,⟨hNear,hFar⟩,hJ,hLast,hMax⟩
    exact ⟨hEta,hEta6,hX,hXY,hYX,hP,hPQ,hQ,hNear,hFar,hJ,hLast,hMax⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3408.claim_6 ↔ Audit.A3408s6.claim_1 := by
  unfold Audit.A3408.claim_6 Audit.A3408s6.claim_1
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    intro eta X Y T P Q J f valid hf hT
    exact h eta X Y P Q J ((intervalAgreement eta X Y P Q J).mpr valid) f hf T hT
  · rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    intro eta X Y P Q J valid f hf T hT
    exact h eta X Y T P Q J f ((intervalAgreement eta X Y P Q J).mp valid) hf hT

end Sub.S3408s6
