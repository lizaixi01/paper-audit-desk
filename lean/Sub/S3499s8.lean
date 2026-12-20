import Mathlib
import Audit.A3499
import Audit.A3499s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3499s8

open Finset

theorem readCount (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range n).filter p).card = (List.range n).countP p := by
  simpa only [List.toFinset_range] using
    (List.nodup_range (n:=n)).card_eq_countP (P:=p)

theorem readLow (S w : List ℕ) :
    Audit.A3499s8.below S w = Audit.A3499.loCountN S w := by
  unfold Audit.A3499s8.below Audit.A3499.loCountN
  exact readCount _ _

theorem readThrough (S w : List ℕ) :
    Audit.A3499s8.through S w = Audit.A3499.hiCountN S w := by
  unfold Audit.A3499s8.through Audit.A3499.hiCountN
  exact readCount _ _

theorem readRankLow (S w : List ℕ) (a : ℕ) :
    Audit.A3499s8.rankBelow S w a = Audit.A3499.rankBeforeN S w a 0 := by
  unfold Audit.A3499s8.rankBelow Audit.A3499.rankBeforeN Audit.A3499s8.preceder Audit.A3499.prevChar
  exact readCount _ _

theorem readRankHigh (S w : List ℕ) (a : ℕ) :
    Audit.A3499s8.rankAbove S w a = Audit.A3499.rankThroughN S w a 0 := by
  unfold Audit.A3499s8.rankAbove Audit.A3499.rankThroughN Audit.A3499s8.preceder Audit.A3499.prevChar
  exact readCount _ _

theorem readC (S : List ℕ) (a : ℕ) :
    Audit.A3499s8.countBefore S a = Audit.A3499.cCountN S a := by
  unfold Audit.A3499s8.countBefore Audit.A3499.cCountN
  rw [List.countP_eq_length_filter]

theorem solution : Audit.A3499.claim_8 ↔ Audit.A3499s8.claim_1 := by
  unfold Audit.A3499.claim_8 Audit.A3499s8.claim_1
  constructor
  · intro h T P i a nxt ht hp hi ha hn
    simpa only [readLow, readThrough, readRankLow, readRankHigh, readC] using
      h T P i a nxt ht hp hi ha hn
  · intro h T P i a nxt ht hp hi ha hn
    simpa only [readLow, readThrough, readRankLow, readRankHigh, readC] using
      h T P i a nxt ht hp hi ha hn

end Sub.S3499s8
