import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3308s24

def CompletelyMonotonicOn (f : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ x : ℝ, 0 < x →
    (-1 : ℝ) ^ n * iteratedDeriv n f x ≥ 0

def claim_1 : Prop :=
  ∀ (f : ℝ → ℝ),
    CompletelyMonotonicOn f ↔
    ∃ σ : MeasureTheory.Measure ℝ,
      (∀ a b c : ℝ, 0 < a → a ≤ b → b ≤ c →
        σ (Set.Ioc a b) ≤ σ (Set.Ioc a c)) ∧
      (∀ t : ℝ, 0 < t →
        MeasureTheory.Integrable
          (fun s : ℝ => Real.exp (-t * s)) (σ.restrict (Set.Ioi 0))) ∧
      (∀ t : ℝ, 0 < t →
        f t = ∫ s : ℝ, Real.exp (-t * s) ∂(σ.restrict (Set.Ioi 0)))

end Audit.A3308s24
