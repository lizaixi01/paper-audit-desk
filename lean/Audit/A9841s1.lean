import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9841s1

def logCM (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → 0 < f x) ∧
  (∀ k : ℕ, ContDiffOn ℝ k (fun x => Real.log (f x)) (Set.Ioi 0)) ∧
  ∀ k : ℕ, 1 ≤ k → ∀ x : ℝ, 0 < x →
    0 ≤ (-1 : ℝ)^k * iteratedDeriv k (fun t => Real.log (f t)) x

def claim_1 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
  ∀ (L : Fin m → Fin n → ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ),
    (∀ i j, 0 < L i j ∧ L i j ≤ 1) →
    (∀ i, 0 < a i ∧ a i ≤ 1 ∧ ∑ j, L i j = a i) →
    (∀ j, 0 < b j ∧ b j ≤ 1 ∧ ∑ i, L i j = b j) →
    (∑ i, a i) = ∑ j, b j →
    (∑ j, b j) = ∑ i, ∑ j, L i j →
    (∑ i, ∑ j, L i j) = ∑ j, ∑ i, L i j →
    (∑ j, ∑ i, L i j) ≤ 1 →
    logCM (fun t => ((∏ i, Real.Gamma (a i*t+1)) * ∏ j, Real.Gamma (b j*t+1)) /
      ∏ i, ∏ j, Real.Gamma (L i j*t+1))

end Audit.A9841s1
