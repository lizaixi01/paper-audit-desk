import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9827s1

open MeasureTheory

def cmPos (f : ℝ → ℝ) : Prop :=
  (∀ k : ℕ, ContDiffOn ℝ k f (Set.Ioi 0)) ∧
  ∀ k : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ (-1 : ℝ)^k * iteratedDeriv k f x

def claim_1 : Prop :=
  ∀ f : ℝ → ℝ, cmPos f ↔
    ∃ μ : Measure ℝ, ∀ t : ℝ, 0 < t →
      IntegrableOn (fun s => Real.exp (-t*s)) (Set.Ici 0) μ ∧
      f t = ∫ s in Set.Ici 0, Real.exp (-t*s) ∂μ

end Audit.A9827s1
