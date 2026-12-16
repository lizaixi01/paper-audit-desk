import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4535s8

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Classical

noncomputable def cutConstant (ε : ℝ) : ℝ :=
  let Φ := fun x : ℝ => cdf (gaussianReal 0 1) x
  Real.sqrt (2 * Real.pi) * Real.exp ((Function.invFun Φ (1 - ε)) ^ 2 / 2)

noncomputable def freq {m : ℕ} (S : Finset (Fin m)) (a : Fin m → ℝ) (z : ℝ) : ℝ :=
  ((S.filter fun i => a i ≤ z).card : ℝ) / S.card

noncomputable def rankValue {m : ℕ} (a : Fin m → ℝ) (k : ℕ) : ℝ :=
  sInf {z : ℝ | k ≤ (Finset.univ.filter fun i => a i ≤ z).card}

noncomputable def median {m : ℕ} (a : Fin m → ℝ) : ℝ :=
  (rankValue a ((m+1)/2) + rankValue a (m/2+1)) / 2

def claim_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Measure ℝ) [IsProbabilityMeasure D] {m n : ℕ}, 0 < m → 0 < n →
    ∀ (S : Finset (Fin m)) (X : Fin m → Fin n → Ω → ℝ),
    S.Nonempty → iIndepFun (fun u : ↥S × Fin n => X u.1.val u.2) P →
    (∀ i ∈ S, ∀ j, HasLaw (X i j) D P) → (∀ i j, AEMeasurable (X i j) P) →
    Integrable id D →
    let μ := ∫ x, x ∂D
    Integrable (fun x => (x - μ)^2) D → Integrable (fun x => |x - μ|^3) D →
    let σ := Real.sqrt (∫ x, (x - μ)^2 ∂D)
    0 < σ →
    let γ := (∫ x, |x - μ|^3 ∂D) / σ^3
    let α := 1 - (S.card : ℝ) / m
    let avg := fun (ω : Ω) i => (∑ j, X i j ω) / (n : ℝ)
    ∀ t ε : ℝ, 0 < t → 0 < ε →
    let ρ := α + Real.sqrt (t / (m * (1 - α))) + 0.4748 * γ / Real.sqrt n
    ρ ≤ 1/2 - ε →
    let r := cutConstant ε * σ / Real.sqrt n * ρ
    (1 - 4 * Real.exp (-2*t) ≤ P.real {ω |
      1/2 ≤ freq Finset.univ (avg ω) (μ + r) ∧ freq Finset.univ (avg ω) (μ - r) ≤ 1/2}) ∧
    1 - 4 * Real.exp (-2*t) ≤ P.real {ω | |median (avg ω) - μ| ≤ r}

end Audit.A4535s8
