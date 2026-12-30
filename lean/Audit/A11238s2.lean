import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11238s2

open Filter MeasureTheory
open scoped Topology

noncomputable def exponentialIntegral173 (x : ℝ) : ℝ :=
  ∫ t : ℝ in Set.Ioi 1, Real.exp (-t * x) / t

noncomputable def g173 {n : ℕ} (p a v : ℝ) (r : Fin n → ℝ) : ℝ :=
  ∑ i, (1 / a) * (1 - (v * Real.exp (v / (p * a * r i))) /
    (p * a * r i) * exponentialIntegral173 (v / (p * a * r i)))

noncomputable def cap173 {n : ℕ} (t p a b v : ℝ) (r : Fin n → ℝ) : ℝ :=
  t * Real.logb 2 (1 + g173 p a v r / (1 + b * g173 p a v r))

def array173 (r : (n : ℕ) → Fin n → ℝ) : Prop :=
  (∀ n i, 0 < r n i) ∧
  ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    (∀ i, r n i ≤ B) ∧ c * n ≤ ∑ i, r n i

def claim_1 : Prop :=
  ∀ up ud dp dd T : ℕ, up + ud + dp + dd = T → 0 < T →
  ∀ a b v : ℝ, 0 < a → 0 ≤ b → 0 < v →
    (∀ (n : ℕ) (r : Fin n → ℝ), 0 < n → (∀ i, 0 < r i) →
      Tendsto (fun p : ℝ => cap173 ((dd : ℝ) / T) p a b v r) atTop
        (𝓝 (((dd : ℝ) / T) * Real.logb 2 (1 + (n : ℝ) / (a + b * n))))) ∧
    (0 < b → ∀ (p : ℝ) (r : (n : ℕ) → Fin n → ℝ), 0 < p → array173 r →
      Tendsto (fun n => cap173 ((dd : ℝ) / T) p a b v (r n)) atTop
        (𝓝 (((dd : ℝ) / T) * Real.logb 2 (1 + 1 / b))))

end Audit.A11238s2
