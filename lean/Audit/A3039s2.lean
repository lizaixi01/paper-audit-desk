import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3039s2

open scoped BigOperators
open MeasureTheory Filter Topology

def PolynomialGrowth {k : ℕ} (p : ℝ) (f : (Fin k → ℝ) → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z : Fin k → ℝ,
    |f z| ≤ C * (1 + ‖z‖ ^ p)

def WassersteinConvergence {k : ℕ} (p : ℝ)
    (x : ℕ → Fin k → ℕ → ℝ) (μ : Measure (Fin k → ℝ)) : Prop :=
  ∀ f : (Fin k → ℝ) → ℝ, Continuous f → PolynomialGrowth p f →
    Tendsto (fun n : ℕ =>
      (n : ℝ)⁻¹ * ∑ i : Fin n, f (fun j => x n j i)) atTop
      (𝓝 (∫ z, f z ∂μ))

noncomputable def DistinctSum {S : Type*} [Fintype S] [DecidableEq S] (n : ℕ)
    (F : (S → Fin n) → ℝ) : ℝ := by
  classical
  exact ∑ b ∈ (Finset.univ : Finset (S → Fin n)).filter (Function.Injective ·), F b

def claim_1 : Prop :=
  ∀ (k : ℕ) (x : ℕ → Fin k → ℕ → ℝ)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ],
    (∀ p : ℝ, 1 ≤ p → WassersteinConvergence p x μ) →
    ∀ (S : Type*) [Fintype S] [DecidableEq S]
      (q : S → (Fin k → ℝ) → ℝ),
      (∀ s : S, Continuous (q s)) →
      (∃ p : ℝ, 1 ≤ p ∧ ∀ s : S, PolynomialGrowth p (q s)) →
      Tendsto (fun n : ℕ =>
        ((n : ℝ) ^ Fintype.card S)⁻¹ *
          DistinctSum n (fun b : S → Fin n =>
            ∏ s : S, q s (fun j => x n j (b s))))
        atTop
        (𝓝 (∏ s : S, ∫ z : Fin k → ℝ, q s z ∂μ)) ∧
      Tendsto (fun n : ℕ =>
        ((n : ℝ) ^ Fintype.card S)⁻¹ *
          ∑ b : S → Fin n, ∏ s : S, q s (fun j => x n j (b s)))
        atTop
        (𝓝 (∏ s : S, ∫ z : Fin k → ℝ, q s z ∂μ))

end Audit.A3039s2
