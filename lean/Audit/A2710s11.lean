import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s11

noncomputable def klVec {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i * Real.log (x i / y i) - x i + y i)

noncomputable def rowSum {n : ℕ} (X : Fin n → Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, X i j

noncomputable def colSum {n : ℕ} (X : Fin n → Fin n → ℝ) : Fin n → ℝ :=
  fun j => ∑ i : Fin n, X i j

noncomputable def transportCost {n : ℕ} (C X : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, C i j * X i j

noncomputable def totalMass {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, v i

noncomputable def uotObjective {n : ℕ} (C : Fin n → Fin n → ℝ) (A B : Fin n → ℝ)
    (τ : ℝ) (X : Fin n → Fin n → ℝ) : ℝ :=
  transportCost C X + τ * klVec (rowSum X) A + τ * klVec (colSum X) B

noncomputable def uotValues {n : ℕ} (C : Fin n → Fin n → ℝ) (A B : Fin n → ℝ)
    (τ : ℝ) : Set ℝ :=
  { y | ∃ X : Fin n → Fin n → ℝ, (∀ (i j : Fin n), 0 ≤ X i j) ∧
      y = uotObjective C A B τ X }

noncomputable def otValues {n : ℕ} (C : Fin n → Fin n → ℝ) (A B : Fin n → ℝ) : Set ℝ :=
  { y | ∃ X : Fin n → Fin n → ℝ, (∀ (i j : Fin n), 0 ≤ X i j) ∧
      (∀ i : Fin n, rowSum X i = A i) ∧ (∀ j : Fin n, colSum X j = B j) ∧
      y = transportCost C X }

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (A B : Fin n → ℝ) (C : Fin n → Fin n → ℝ),
    (∀ i : Fin n, 0 < A i) → (∀ i : Fin n, 0 < B i) →
    (∀ (i j : Fin n), 0 ≤ C i j) →
    totalMass A = totalMass B →
    Filter.Tendsto
      (fun τ : ℝ => sInf (uotValues C A B τ))
      Filter.atTop
      (nhds (sInf (otValues C A B)))

end Audit.A2710s11
