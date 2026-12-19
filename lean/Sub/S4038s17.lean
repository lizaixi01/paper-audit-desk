import Audit.A4038
import Audit.A4038s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4038s17

private def newTrace {n m : ℕ} (P : Audit.A4038.lsrTrack n m) : Audit.A4038s17.Trace n m :=
  ⟨P.L,P.b,P.A,P.B,P.C,P.g,P.t⟩
private def oldTrace {n m : ℕ} (T : Audit.A4038s17.Trace n m) : Audit.A4038.lsrTrack n m :=
  ⟨T.stages,T.beta,T.activeSets,T.workingSets,T.maxCorr,T.gramSolution,T.stepLength⟩

private theorem runAgreement {n m : ℕ} (X : Audit.A4038.lsrX n m) (y : Audit.A4038.lsrV n) (P : Audit.A4038.lsrTrack n m) :
    Audit.A4038.lsrRun Audit.A4038.lsrMode.ordinary X y P ↔ Audit.A4038s17.ordinaryRun X y (newTrace P) := by
  constructor
  · rintro ⟨⟨hzero,hinit,hsteps⟩,hfinish⟩
    refine ⟨⟨hzero,hinit,?_⟩,hfinish⟩
    intro k hk
    obtain ⟨choose,move⟩ := hsteps k hk
    obtain ⟨hC,hmax,hA,hGram,hB⟩ := choose
    obtain ⟨ht,hupdate,gamma,hnext,hEnd⟩ := move
    rcases hEnd with ⟨hg,_,hset⟩ | hWrong
    · refine ⟨⟨hC,hmax,hA,⟨hGram.ne,hGram.gram⟩,hB⟩,⟨ht,hupdate,?_,hset⟩⟩
      change Audit.A4038.lsrNext X (Audit.A4038.lsrCC X y P k) (P.B k) (P.C k) (P.g k) (P.t k)
      rw [hg]
      exact hnext
    · cases hWrong.1
  · rintro ⟨⟨hzero,hinit,hsteps⟩,hfinish⟩
    refine ⟨⟨hzero,hinit,?_⟩,hfinish⟩
    intro k hk
    obtain ⟨⟨hC,hmax,hA,hGram,hB⟩,⟨ht,hupdate,hnext,hset⟩⟩ := hsteps k hk
    refine ⟨⟨hC,hmax,hA,⟨hGram.1,hGram.2⟩,hB⟩,⟨ht,hupdate,P.t k,hnext,?_⟩⟩
    exact Or.inl ⟨rfl,(fun hwrong => by cases hwrong),hset⟩

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A4038.claim_17 ↔ Audit.A4038s17.claim_1 := by
  unfold Audit.A4038.claim_17 Audit.A4038s17.claim_1
  constructor
  · intro h n m X hX
    obtain ⟨G,P,hG⟩ := h n m X hX
    refine ⟨G,fun y => newTrace (P y),?_⟩
    intro k hk
    obtain ⟨ho,hm,hp⟩ := hG k hk
    refine ⟨ho,hm,?_⟩
    intro y hy
    obtain ⟨hr,h1,h2,h3,h4⟩ := hp y hy
    exact ⟨(runAgreement X y (P y)).mp hr,h1,h2,h3,h4⟩
  · intro h n m X hX
    obtain ⟨G,P,hG⟩ := h n m X hX
    refine ⟨G,fun y => oldTrace (P y),?_⟩
    intro k hk
    obtain ⟨ho,hm,hp⟩ := hG k hk
    refine ⟨ho,hm,?_⟩
    intro y hy
    obtain ⟨hr,h1,h2,h3,h4⟩ := hp y hy
    exact ⟨(runAgreement X y (oldTrace (P y))).mpr hr,h1,h2,h3,h4⟩

end Sub.S4038s17
