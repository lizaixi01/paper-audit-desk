import Audit.A4038
import Audit.A4038s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4038s27

private def newTrace {n m : ℕ} (P : Audit.A4038.lsrTrack n m) : Audit.A4038s27.Trace n m :=
  ⟨P.L,P.b,P.A,P.B,P.C,P.g,P.t⟩
private def oldTrace {n m : ℕ} (T : Audit.A4038s27.Trace n m) : Audit.A4038.lsrTrack n m :=
  ⟨T.stages,T.beta,T.activeSets,T.workingSets,T.maxCorr,T.gramSolution,T.stepLength⟩

private theorem runAgreement {n m : ℕ} (X : Audit.A4038.lsrX n m) (y : Audit.A4038.lsrV n) (P : Audit.A4038.lsrTrack n m) :
    Audit.A4038.lsrRun Audit.A4038.lsrMode.ordinary X y P ↔ Audit.A4038s27.ordinaryRun X y (newTrace P) := by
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
theorem solution : Audit.A4038.claim_27 ↔ Audit.A4038s27.claim_1 := by
  unfold Audit.A4038.claim_27 Audit.A4038s27.claim_1
  constructor
  · intro h n m X y T hX hy hr hs
    exact h n m X y (oldTrace T) hX hy ((runAgreement X y (oldTrace T)).mpr hr) hs
  · intro h n m X y P hX hy hr hs
    exact h n m X y (newTrace P) hX hy ((runAgreement X y P).mp hr) hs

end Sub.S4038s27
