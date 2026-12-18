import Audit.A3358
import Audit.A3358s49

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3358s49

private def newTrace {n m : ℕ} (P : Audit.A3358.lsrTrack n m) : Audit.A3358s49.Trace n m :=
  ⟨P.L,P.b,P.A,P.B,P.C,P.g,P.t⟩
private def oldTrace {n m : ℕ} (P : Audit.A3358s49.Trace n m) : Audit.A3358.lsrTrack n m :=
  ⟨P.stages,P.beta,P.activeSets,P.workingSets,P.maxCorr,P.gramSolution,P.stepLength⟩

private theorem runAgreement {n m : ℕ} (X : Audit.A3358.lsrX n m) (y : Audit.A3358.lsrV n)
    (P : Audit.A3358.lsrTrack n m) :
    Audit.A3358.lsrPlusRun X y P ↔ Audit.A3358s49.positiveRun X y (newTrace P) := by
  constructor
  · rintro ⟨hz,ha,ht,hs⟩
    refine ⟨hz,ha,ht,?_⟩
    intro k hk
    obtain ⟨hC,hmax,hall,hg,ht,hb,gamma,hgmin,hn⟩ := hs k hk
    exact ⟨⟨hC,hmax,hall,⟨hg.ne,hg.gram⟩⟩,ht,hb,gamma,hgmin,hn⟩
  · rintro ⟨hz,ha,ht,hs⟩
    refine ⟨hz,ha,ht,?_⟩
    intro k hk
    obtain ⟨⟨hC,hmax,hall,hg⟩,ht,hb,gamma,hgmin,hn⟩ := hs k hk
    exact ⟨hC,hmax,hall,⟨hg.1,hg.2⟩,ht,hb,gamma,hgmin,hn⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3358.claim_49 ↔ Audit.A3358s49.claim_1 := by
  unfold Audit.A3358.claim_49 Audit.A3358s49.claim_1
  constructor
  · intro h n m X y hX hy
    rintro ⟨Q,hQ,hs⟩
    obtain ⟨P,hP,hp,hc,hv⟩ := h n m X y hX hy ⟨oldTrace Q,(runAgreement X y (oldTrace Q)).mpr hQ,hs⟩
    exact ⟨newTrace P,(runAgreement X y P).mp hP,hp,hc,hv⟩
  · intro h n m X y hX hy
    rintro ⟨Q,hQ,hs⟩
    obtain ⟨P,hP,hp,hc,hv⟩ := h n m X y hX hy ⟨newTrace Q,(runAgreement X y Q).mp hQ,hs⟩
    exact ⟨oldTrace P,(runAgreement X y (oldTrace P)).mpr hP,hp,hc,hv⟩

end Sub.S3358s49
