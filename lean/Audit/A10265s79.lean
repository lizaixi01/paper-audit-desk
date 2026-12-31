import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s79

def figure6MatrixOrder : ℕ := 1000

def figure6RealizationCount : ℕ := 500

def figure6SingularValuesPerRealization : ℕ := figure6MatrixOrder

def figure6EigenvaluesPerRealization : ℕ := figure6MatrixOrder

def figure6SingularValueCount : ℕ :=
  figure6RealizationCount * figure6SingularValuesPerRealization

def figure6EigenvalueCount : ℕ :=
  figure6RealizationCount * figure6EigenvaluesPerRealization

def figure6OriginBinPercentageMiddle : ℕ := 32

def figure6OriginBinPercentageRight : ℕ := 94

def figure6OriginBinMiddleCount : ℕ := 160000

def figure6OriginBinRightCount : ℕ := 470000

noncomputable def figure6GaussianMean : ℝ := 0

noncomputable def figure6GaussianVariance : ℝ :=
  (1 : ℝ) / (figure6MatrixOrder : ℝ)

noncomputable def figure6GaussianEntryStdev : ℝ :=
  (1 : ℝ) / Real.sqrt (figure6MatrixOrder : ℝ)

noncomputable def figure6HistogramBinWidth : ℝ := (1 : ℝ) / 10

def claim_1 : Prop :=
  figure6MatrixOrder = 1000 ∧
  figure6RealizationCount = 500 ∧
  figure6GaussianMean = 0 ∧
  figure6GaussianVariance = (1 : ℝ) / 1000 ∧
  figure6GaussianEntryStdev = (1 : ℝ) / Real.sqrt 1000 ∧
  figure6SingularValuesPerRealization = 1000 ∧
  figure6EigenvaluesPerRealization = 1000 ∧
  figure6SingularValueCount = 500000 ∧
  figure6SingularValueCount = 5 * 100000 ∧
  figure6EigenvalueCount = figure6SingularValueCount ∧
  figure6EigenvalueCount = 500000 ∧
  figure6HistogramBinWidth = (1 : ℝ) / 10 ∧
  (figure6OriginBinMiddleCount : ℝ) =
    (figure6OriginBinPercentageMiddle : ℝ) / 100 *
      (figure6EigenvalueCount : ℝ) ∧
  (figure6OriginBinRightCount : ℝ) =
    (figure6OriginBinPercentageRight : ℝ) / 100 *
      (figure6EigenvalueCount : ℝ)

end Audit.A10265s79
