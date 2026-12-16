import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.GetD

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4535s8

open MeasureTheory ProbabilityTheory

noncomputable def normalFactor (ε : ℝ) : ℝ :=
  let Φ := fun z : ℝ => (gaussianReal 0 1).real (Set.Iic z)
  Real.sqrt (2 * Real.pi) * Real.exp ((Function.invFun Φ (1 - ε)) ^ 2 / 2)

noncomputable def rowMeans {m n : ℕ} (x : Fin m → Fin n → ℝ) (i : Fin m) : ℝ :=
  (∑ j : Fin n, x i j) / (n : ℝ)

noncomputable def pHat {m : ℕ} (y : Fin m → ℝ) (z : ℝ) : ℝ :=
  (∑ i : Fin m, if y i ≤ z then (1 : ℝ) else 0) / (m : ℝ)

noncomputable def sampleMedian {m : ℕ} (y : Fin m → ℝ) : ℝ :=
  let ys := ((Finset.univ : Finset (Fin m)).val.map y).sort (· ≤ ·)
  (ys.getD ((m - 1) / 2) 0 + ys.getD (m / 2) 0) / 2

def claim_1 : Prop :=
  ∀ (m n : ℕ) (B : Finset (Fin m)), 0 < m → 0 < n → B.card < m →
  ∀ (D : Measure ℝ) (P : Measure (Fin m → Fin n → ℝ)),
    IsProbabilityMeasure D → IsProbabilityMeasure P →
    (∀ i : Fin m, i ∉ B → ∀ j : Fin n, P.map (fun x => x i j) = D) →
    iIndepFun (fun (k : {i : Fin m // i ∉ B} × Fin n) (x : Fin m → Fin n → ℝ) =>
      x k.1.val k.2) P →
    Integrable (fun u : ℝ => u) D →
    let μ : ℝ := ∫ u, u ∂D
    let σ := Real.sqrt (∫ u, (u - μ) ^ 2 ∂D)
    Integrable (fun u => (u - μ) ^ 2) D → 0 < σ →
    Integrable (fun u => |u - μ| ^ 3) D →
    let γ : ℝ := (∫ u, |u - μ| ^ 3 ∂D) / σ ^ 3
    let α : ℝ := (B.card : ℝ) / (m : ℝ)
    ∀ t ε : ℝ, 0 < t → 0 < ε →
      let a := α + Real.sqrt (t / ((m : ℝ) * (1 - α))) + 0.4748 * γ / Real.sqrt n
      a ≤ 1 / 2 - ε →
      let r := normalFactor ε * σ / Real.sqrt n * a
      (1 - 4 * Real.exp (-2 * t) ≤
        P.real {x | 1 / 2 ≤ pHat (rowMeans x) (μ + r) ∧
          pHat (rowMeans x) (μ - r) ≤ 1 / 2}) ∧
      (1 - 4 * Real.exp (-2 * t) ≤
        P.real {x | |sampleMedian (rowMeans x) - μ| ≤ r})

end Audit.A4535s8
