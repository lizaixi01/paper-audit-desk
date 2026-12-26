import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9842s1

open MeasureTheory

def cmPos (f : ℝ → ℝ) : Prop :=
  (∀ k : ℕ, ContDiffOn ℝ k f (Set.Ioi 0)) ∧
  ∀ k : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ (-1 : ℝ)^k * iteratedDeriv k f x

def logCM (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → 0 < f x) ∧
  (∀ k : ℕ, ContDiffOn ℝ k (fun x => Real.log (f x)) (Set.Ioi 0)) ∧
  ∀ k : ℕ, 1 ≤ k → ∀ x : ℝ, 0 < x →
    0 ≤ (-1 : ℝ)^k * iteratedDeriv k (fun t => Real.log (f t)) x

def stieltjesFn (f : ℝ → ℝ) : Prop :=
  ∃ (a b : ℝ) (μ : Measure ℝ), 0 ≤ a ∧ 0 ≤ b ∧
    IntegrableOn (fun s : ℝ => (1+s)⁻¹) (Set.Ioi 0) μ ∧
    ∀ x : ℝ, 0 < x → IntegrableOn (fun s => (x+s)⁻¹) (Set.Ioi 0) μ ∧
      f x = a / x + b + ∫ s in Set.Ioi 0, (x+s)⁻¹ ∂μ

def claim_1 : Prop :=
  (∀ f : ℝ → ℝ, stieltjesFn f → logCM f) ∧
  (∃ f : ℝ → ℝ, logCM f ∧ ¬ stieltjesFn f) ∧
  (∀ f : ℝ → ℝ, logCM f → cmPos f) ∧
  (∃ f : ℝ → ℝ, cmPos f ∧ ¬ logCM f)

end Audit.A9842s1
