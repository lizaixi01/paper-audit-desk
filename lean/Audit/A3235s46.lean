import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3235s46

open Filter
open scoped BigOperators Topology

private def rowTotal {m n : ℕ} (a : Fin m → Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ j, a i j

private def colTotal {m n : ℕ} (a : Fin m → Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i, a i j

private def positiveWeights {m n : ℕ} (a : Fin m → Fin n → ℝ) : Prop :=
  ∀ i j, 0 < a i j

private noncomputable def printedRatio {m n : ℕ}
    (a : Fin m → Fin n → ℝ) (i : Fin m) (r : ℝ) (f : ℝ → ℝ) :=
  ((∏ k, f (rowTotal a k)) * (∏ j, f (colTotal a j))) /
    (∏ _outer : Fin n, ∏ j : Fin n, f (a i j)) ^ r

private def weightTotal {m n : ℕ} (a : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, a i j

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n → ∀ (a : Fin m → Fin n → ℝ),
    positiveWeights a → ∀ (i : Fin m) (r : ℝ), r ≤ 2 →
      let c := ((m : ℝ) + n - m * n * r) / 2
      let fixedTerm := c * Real.log (2 * Real.pi) +
        (1 / 2 : ℝ) * Real.log
          (((∏ k, rowTotal a k) * (∏ j, colTotal a j)) /
            (∏ _outer : Fin n, ∏ j : Fin n, (a i j) ^ r))
      Tendsto (fun t =>
        (c * Real.log t + t * Real.log (printedRatio a i r (fun x => x ^ x)) +
          t * (Real.log t - 1) * (2 - r) * weightTotal a) + fixedTerm) atTop atTop

end Audit.A3235s46
