import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3633s6

def paperWeightSum {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) : ℝ :=
  ∑ a, w a

def paperExpectation {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  ∑ a, w a * X a

def paperVariance {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  paperExpectation w (fun a => X a ^ 2) - (paperExpectation w X) ^ 2

def paperSubgaussian {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (Y : Ω → ℝ) (τ : ℝ) : Prop :=
  0 < τ ∧
  ∀ l : ℝ,
    paperExpectation w (fun a => Real.exp (l * Y a)) ≤
      Real.exp (l ^ 2 * τ ^ 2 / 2)

def claim_1 : Prop :=
  ∀ (Ω : Type*) [Fintype Ω] (w : Ω → ℝ) (X Y : Ω → ℝ) (τ : ℝ),
    (∀ a, 0 ≤ w a) →
    paperWeightSum w = 1 →
    paperSubgaussian w Y τ →
    τ ≤ 1 / 3 →
    paperExpectation w (fun a => X a * Real.exp (Y a)) ≤
        paperExpectation w X +
          Real.sqrt (paperExpectation w (fun a => X a ^ 2)) * (τ + 3 * τ ^ 2) ∧
      paperExpectation w (fun a => X a * Real.exp (Y a)) ≤
        paperExpectation w X +
          (Real.sqrt (paperVariance w X) + paperExpectation w X) *
            (τ + 3 * τ ^ 2)

end Audit.A3633s6
