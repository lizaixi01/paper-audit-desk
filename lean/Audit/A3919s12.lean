import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3919s12

open scoped BigOperators
open Filter Set

private def rowTotal {m n : ℕ} (weight : Fin m → Fin n → ℝ) (i : Fin m) :=
  ∑ j, weight i j

private def columnTotal {m n : ℕ} (weight : Fin m → Fin n → ℝ) (j : Fin n) :=
  ∑ i, weight i j

private noncomputable def gammaQuotient {m n : ℕ} (weight : Fin m → Fin n → ℝ)
    (exponent t : ℝ) : ℝ :=
  ((∏ i, Real.Gamma (1 + rowTotal weight i * t)) *
    (∏ j, Real.Gamma (1 + columnTotal weight j * t))) /
    Real.rpow (∏ i, ∏ j, Real.Gamma (1 + weight i j * t)) exponent

private def completelyMonotonic (f : ℝ → ℝ) : Prop :=
  (∀ (k : ℕ) (t : ℝ), 0 < t → DifferentiableAt ℝ (iteratedDeriv k f) t) ∧
    (∀ (k : ℕ) (t : ℝ), 0 < t → 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k f t)

private noncomputable def logRate {m n : ℕ} (weight : Fin m → Fin n → ℝ)
    (exponent : ℝ) (t : ℝ) : ℝ :=
  deriv (fun x => Real.log (gammaQuotient weight exponent x)) t

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (weight : Fin m → Fin n → ℝ) (ρ : ℝ), (∀ i j, 0 < weight i j) → ρ ≤ 2 →
    let secondLogDerivative := deriv (logRate weight ρ)
    let endpoint := Real.pi ^ 2 / 6 *
      ((∑ i, (rowTotal weight i) ^ 2) + (∑ j, (columnTotal weight j) ^ 2) -
        ρ * ∑ i, ∑ j, (weight i j) ^ 2)
    completelyMonotonic secondLogDerivative ∧
      secondLogDerivative '' Ioi 0 = Ioo 0 endpoint

end Audit.A3919s12
