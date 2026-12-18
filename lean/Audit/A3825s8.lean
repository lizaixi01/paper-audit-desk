import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3825s8

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal

def sdProbability {a : ℕ} (q : Fin a → ℝ) : Prop :=
  (∀ x, 0 ≤ q x) ∧ (∑ x, q x) = 1

noncomputable def sdEntropy {a : ℕ} (q : Fin a → ℝ) : ℝ :=
  (∑ x, Real.negMulLog (q x)) / Real.log 2

noncomputable def sdMutual {a b : ℕ} (K : Fin a → Fin b → ℝ) (q : Fin a → ℝ) : ℝ :=
  sdEntropy (fun y => ∑ x, q x * K x y) - ∑ x, q x * sdEntropy (K x)

abbrev Word (a n : ℕ) := Fin n → Fin a

def sdConstrained {a : ℕ} (q : Fin a → ℝ)
    (p : (n : ℕ) → Word a n → ℝ≥0∞) : Prop :=
  (∀ n, ∑ s, p n s = 1) ∧
  ∀ n (i : Fin n) x, (∑ s ∈ Finset.univ.filter (fun s => s i = x), p n s) =
    ENNReal.ofReal (q x)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (a b : ℕ), 0 < a → 0 < b →
    ∀ (K : Fin a → Fin b → ℝ) (q : Fin a → ℝ),
    (∀ x y, 0 ≤ K x y) → (∀ x, ∑ y, K x y = 1) → sdProbability q →
    ∀ p : (n : ℕ) → Word a n → ℝ≥0∞, sdConstrained q p →
    ∃ (R : Type) (ms : MeasurableSpace R), letI := ms
      ∃ (μ : Measure R), IsProbabilityMeasure μ ∧
      ∃ (enc : (n : ℕ) → Word a n → R → List Bool)
        (dec : (n : ℕ) → R → List Bool → Word b n),
        (∀ n s, @Measurable R (List Bool) _ ⊤ (enc n s)) ∧
        (∀ n s, Measurable (fun r => dec n r (enc n s r))) ∧
        (∀ n (s : Word a n) (t : Word b n),
          μ {r | dec n r (enc n s r) = t} = ENNReal.ofReal (∏ i, K (s i) (t i))) ∧
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n : ℕ =>
            ∫⁻ r, ∑ s,
              if (n : ℝ) * (sdMutual K q + ε) < (enc n s r).length
              then p n s else 0 ∂μ) atTop (𝓝 0)

end Audit.A3825s8
