import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10680s1

-- Independent posterior draws. Ties have probability zero.
noncomputable def tsPick {n : ℕ} (s f : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : ℝ :=
  (MeasureTheory.Measure.pi (fun j : Fin (n + 1) =>
    ProbabilityTheory.betaMeasure ((s j : ℝ) + 1) ((f j : ℝ) + 1))).real
      {θ : Fin (n + 1) → ℝ | ∀ j, θ j ≤ θ i}

-- Algorithm 2 integrates out the fresh reward. The success probability is μ i.
-- Arm 0 represents arm 1 of the paper. Count regret for all T plays.
noncomputable def tsRegret {n : ℕ} (μ : Fin (n + 1) → ℝ) :
    ℕ → (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℕ) → ℝ
  | 0, _, _ => 0
  | t + 1, s, f =>
      ∑ i, tsPick s f i * (μ 0 - μ i +
        μ i * tsRegret μ t (Function.update s i (s i + 1)) f +
        (1 - μ i) * tsRegret μ t s (Function.update f i (f i + 1)))

-- [REPAIR] Horizon: express the uniform finite-time big O from T = 2 onward since log 1 = 0.
def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (μ : Fin (n + 1) → ℝ), (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) →
    (∀ i : Fin n, μ i.succ < μ 0) →
    ∀ T : ℕ, 2 ≤ T →
      tsRegret μ T 0 0 ≤
        C * (∑ i : Fin n, 1 / (μ 0 - μ i.succ) ^ 2) ^ 2 * Real.log T

end Audit.A10680s1
