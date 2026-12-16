import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2708s24

def componentMass {n : ℕ} (C : Finset (Finset (Fin n))) (k B : ℕ) : ℕ :=
  ∑ S ∈ C, if k ≤ S.card ∧ S.card < B * k then S.card else 0

def safeCount {n : ℕ} (safe : Finset (Finset (Fin n))) : ℕ :=
  safe.card

def claim_1 : Prop :=
  ∀ (n k B : ℕ) (α D : ℝ),
    0 < α → 0 < D → 2 ≤ B → 0 < k →
    ∀ (r X : ℕ),
      (r : ℝ) ≥ α * n / (B * k) →
      (X : ℝ) > (r : ℝ) * Real.exp (-2 * B * D) / 2 →
      (k : ℝ) * X > α * Real.exp (-2 * B * D) * n / (2 * B)

end Audit.A2708s24
