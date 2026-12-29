import Audit.A10897
import Audit.A10897s1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10927

open Audit.A10897 Audit.A10897s1
private theorem freq (x t : ℝ) : x * (1 / t) = x / t := by rw [mul_one_div]

private theorem sendCompat {N M : ℕ} (T : ℝ) (tx : ℝ → ℂ) (X : Fin N → Fin M → ℂ) :
    launch T (1/T) X tx = otSend T tx X := by
  funext u
  simp only [launch, otSend, freq]
  rfl

theorem solution : Audit.A10897.claim_1 ↔ Audit.A10897s1.claim_1 := by
  constructor
  · intro hi N M P T df X tx rx h τ ν hn hm ht hdf n m
    subst df
    simp only [sendCompat, freq]
    exact hi N M P T tx rx h τ ν X hn hm ht n m
  · intro hi N M P T tx rx h τ ν X hn hm ht
    dsimp only
    intro n m
    have e := hi N M P T (1/T) X tx rx h τ ν hn hm ht rfl n m
    simp only [sendCompat, freq] at e
    exact e

end Sub.S10927
