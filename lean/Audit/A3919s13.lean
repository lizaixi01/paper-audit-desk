import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3919s13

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
    ∀ (weight : Fin m → Fin n → ℝ), (∀ i j, 0 < weight i j) →
    let g := logRate weight 2
    let topEndpoint := Real.log
      (((∏ i, Real.rpow (rowTotal weight i) (rowTotal weight i)) *
        (∏ j, Real.rpow (columnTotal weight j) (columnTotal weight j))) /
        (∏ i, ∏ j, Real.rpow (weight i j) (weight i j)) ^ 2)
    (∀ t, 0 < t → g t = deriv (gammaQuotient weight 2) t / gammaQuotient weight 2 t) ∧
    (∀ t, 0 < t → 0 ≤ g t) ∧ (∀ t, 0 < t → DifferentiableAt ℝ g t) ∧
    completelyMonotonic (deriv g) ∧
      g '' Ioi 0 = Ioo 0 topEndpoint

end Audit.A3919s13
