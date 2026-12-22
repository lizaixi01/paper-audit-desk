import Audit.A4061
import Audit.A4061s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9390

open Audit.A4061

-- Transposing the design matrix changes only the indexing of its columns.
theorem solution : Audit.A4061.claim_10 ↔ Audit.A4061s10.claim_1 := by
  constructor
  · intro h n m X y b d g hy hx hi
    let Y : LX n m := fun j i => X i j
    have des : lrDesign Y := by
      constructor
      · intro j
        simpa only [lrCentered, lrSq, lrDot, Y, pow_two] using hx j
      · intro a ha
        funext j
        exact hi a (fun i => by simpa only [lrFit, Y, mul_comm, Pi.zero_apply] using congrFun ha i) j
    simpa only [lrLoss, lrSq, lrDot, lrPlus, lrC, lrFit, Y, Pi.sub_apply, zero_mul, mul_zero, add_zero, pow_two, mul_comm] using
      h n m Y y b d g des hy
  · intro h n m X y b d g hx hy
    let Y := fun i j => X j i
    have ind : ∀ a : LV m, (∀ i, (∑ j, Y i j * a j) = 0) → ∀ j, a j = 0 := by
      intro a ha
      have he : lrFit X a = 0 := by
        funext i
        simpa only [lrFit, Y, mul_comm, Pi.zero_apply] using ha i
      exact fun j => congrFun (hx.2 a he) j
    have cols : ∀ j, (∑ i, Y i j) = 0 ∧ (∑ i, (Y i j)^2) = 1 := by
      intro j
      simpa only [lrCentered, lrSq, lrDot, Y, pow_two] using hx.1 j
    simpa only [lrLoss, lrSq, lrDot, lrPlus, lrC, lrFit, Y, Pi.sub_apply, zero_mul, mul_zero, add_zero, pow_two, mul_comm] using
      h n m Y y b d g hy cols ind

end Sub.S9390
