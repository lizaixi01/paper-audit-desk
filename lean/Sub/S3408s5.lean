import Audit.A3408
import Audit.A3408s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3408s5

private theorem intervalAgreement (eta X Y : ℝ) (P Q : ℕ → ℝ) (J : ℕ) :
    Audit.A3408.ValidIntervals eta X Y P Q J ↔
      Audit.A3408s5.admissible eta X Y P Q J := by
  constructor
  · rintro ⟨hEta,hEta6,hX,hXY,hYX,hP,hPQ,hQ,hNear,hFar,hJ,hLast,hMax⟩
    exact ⟨hEta,hEta6,hX,hXY,hYX,hP,hPQ,hQ,⟨hNear,hFar⟩,hJ,hLast,hMax⟩
  · rintro ⟨hEta,hEta6,hX,hXY,hYX,hP,hPQ,hQ,⟨hNear,hFar⟩,hJ,hLast,hMax⟩
    exact ⟨hEta,hEta6,hX,hXY,hYX,hP,hPQ,hQ,hNear,hFar,hJ,hLast,hMax⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3408.claim_5 ↔ Audit.A3408s5.claim_1 := by
  unfold Audit.A3408.claim_5 Audit.A3408s5.claim_1
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C, ?_⟩
    intro eta hp hlt
    obtain ⟨Xmin,hbound⟩ := h eta hp hlt
    refine ⟨Xmin,?_⟩
    intro X Y r P Q J f valid hX hf hr hp1 hq1
    exact hbound X Y P Q J ((intervalAgreement eta X Y P Q J).mpr valid)
      hX f hf r hr hp1 hq1
  · rintro ⟨C,h⟩
    refine ⟨C, ?_⟩
    intro eta hp hlt
    obtain ⟨Xmin,hbound⟩ := h eta hp hlt
    refine ⟨Xmin,?_⟩
    intro X Y P Q J valid hX f hf r hr hp1 hq1
    exact hbound X Y r P Q J f ((intervalAgreement eta X Y P Q J).mp valid)
      hX hf hr hp1 hq1

end Sub.S3408s5
