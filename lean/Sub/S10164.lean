import Audit.A4038
import Audit.A3358s49

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10164

/- Positive Lasso, arXiv math/0406456v2, p.16, (3.18)–(3.19).
This compares A4038.claim_49 to the existing independent A3358s49.claim_1.
The latter was registered for the earlier A3358.claim_49 (classified 轻微).
This is only a correspondence of statements, not a new counterexample or
a request for a severity change. -/
open Audit.A4038 Audit.A3358s49
-- Keep the mode declaration with its standalone deriving line during pruning.
open Audit.A4038.lsrMode
variable {n m : ℕ}

def toTrace (P : lsrTrack n m) : Trace n m :=
  ⟨P.L, P.b, P.A, P.B, P.C, P.g, P.t⟩
def toTrack (T : Trace n m) : lsrTrack n m :=
  ⟨T.stages, T.beta, T.activeSets, T.workingSets, T.maxCorr,
    T.gramSolution, T.stepLength⟩

theorem runMatch (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) :
    lsrPlusRun X y P ↔ positiveRun X y (toTrace P) := by
  constructor
  · rintro ⟨h0,ha,hf,hs⟩
    refine ⟨h0,ha,hf,fun k hk => ?_⟩
    obtain ⟨hc,hub,hac,hface,ht,hb,hg⟩ := hs k hk
    exact ⟨⟨hc,hub,hac,⟨hface.ne,hface.gram⟩⟩,ht,hb,hg⟩
  · rintro ⟨h0,ha,hf,hs⟩
    refine ⟨h0,ha,hf,fun k hk => ?_⟩
    obtain ⟨⟨hc,hub,hac,hface⟩,ht,hb,hg⟩ := hs k hk
    exact ⟨hc,hub,hac,⟨hface.1,hface.2⟩,ht,hb,hg⟩

theorem solution : Audit.A4038.claim_49 ↔ Audit.A3358s49.claim_1 := by
  constructor
  · intro H n m X y hX hy hex
    obtain ⟨Q,hq,hpost⟩ := hex
    obtain ⟨P,hp,hp1,hbudget,hpath⟩ :=
      H n m X y hX hy ⟨toTrack Q,(runMatch X y (toTrack Q)).mpr hq,hpost⟩
    exact ⟨toTrace P,(runMatch X y P).mp hp,hp1,hbudget,hpath⟩
  · intro H n m X y hX hy hex
    obtain ⟨P,hp,hpost⟩ := hex
    obtain ⟨T,ht,ht1,hbudget,hpath⟩ :=
      H n m X y hX hy ⟨toTrace P,(runMatch X y P).mp hp,hpost⟩
    exact ⟨toTrack T,(runMatch X y (toTrack T)).mpr ht,ht1,hbudget,hpath⟩

end Sub.S10164
