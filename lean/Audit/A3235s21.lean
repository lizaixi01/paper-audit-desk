import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3235s21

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

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (weight : Fin m → Fin n → ℝ), (∀ i j, 0 < weight i j) →
      MonotoneOn (gammaQuotient weight 2) (Ioi 0) ∧
      ConvexOn ℝ (Ioi 0) (fun t => Real.log (gammaQuotient weight 2 t)) ∧
      gammaQuotient weight 2 '' Ioi 0 = Ioi 1

end Audit.A3235s21
