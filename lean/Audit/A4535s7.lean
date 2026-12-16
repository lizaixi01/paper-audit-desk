import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4535s7

open MeasureTheory ProbabilityTheory

noncomputable def normalFactor (ε : ℝ) : ℝ :=
  let Φ := fun z : ℝ => (gaussianReal 0 1).real (Set.Iic z)
  Real.sqrt (2 * Real.pi) * Real.exp ((Function.invFun Φ (1 - ε)) ^ 2 / 2)

noncomputable def rowMeans {m n : ℕ} (x : Fin m → Fin n → ℝ) (i : Fin m) : ℝ :=
  (∑ j : Fin n, x i j) / (n : ℝ)

noncomputable def pTilde {m : ℕ} (B : Finset (Fin m)) (y : Fin m → ℝ) (z : ℝ) : ℝ :=
  let α : ℝ := (B.card : ℝ) / (m : ℝ)
  (∑ i ∈ Finset.univ \ B, if y i ≤ z then (1 : ℝ) else 0) / ((m : ℝ) * (1 - α))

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
      1 - 4 * Real.exp (-2 * t) ≤
        P.real {x | 1 / 2 + α ≤ pTilde B (rowMeans x) (μ + r) ∧
          pTilde B (rowMeans x) (μ - r) ≤ 1 / 2 - α}

end Audit.A4535s7
