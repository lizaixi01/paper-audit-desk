import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3919s14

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

private noncomputable def logRate {m n : ℕ} (weight : Fin m → Fin n → ℝ)
    (exponent : ℝ) (t : ℝ) : ℝ :=
  deriv (fun x => Real.log (gammaQuotient weight exponent x)) t

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (weight : Fin m → Fin n → ℝ) (ρ p : ℝ), (∀ i j, 0 < weight i j) → ρ < 2 →
    let g := logRate weight p
    MonotoneOn g (Ioi 0) ∧ ConcaveOn ℝ (Ioi 0) g ∧
      g '' Ioi 0 = Ioi (-Real.eulerMascheroniConstant * (2 - ρ) * ∑ i, ∑ j, weight i j)

end Audit.A3919s14
