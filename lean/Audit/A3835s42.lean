import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s42

def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (μ : ℝ) (x : Fin n → ℝ) (k l : ℕ),
    0 < n →
    A.IsSymm →
    A.mulVec x = μ • x →
    (∀ i, 0 < x i) →
    let C : Matrix (Fin n) (Fin n) ℝ :=
      A ^ 2 - (↑(k + 1 - l) : ℝ) • A - (↑((n - 1) * l) : ℝ) • 1
    let lam : ℝ := μ ^ 2 - (↑(k + 1 - l) : ℝ) * μ - ↑((n - 1) * l)
    (∀ i, (C.mulVec (fun _ => 1)) i ≤ 0) →
    dotProduct x (C.mulVec (fun _ => 1)) ≤ 0 →
    C.mulVec x = lam • x ∧ lam ≤ 0

end Audit.A3835s42
