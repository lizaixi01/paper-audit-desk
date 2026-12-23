import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9212

def defectOdd (ell n d : ℕ) (A : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ A, B.card % ell ≠ 0) ∧
    ∀ B ∈ A, (A.filter (fun C => C ≠ B ∧ (B ∩ C).card % ell ≠ 0)).card ≤ d

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ell d n : ℕ), Nat.Prime ell →
    ∀ A : Finset (Finset (Fin n)), defectOdd ell n d A →
      C * (d : ℝ) * Real.log (d : ℝ) ≤ (n : ℝ) →
        (A.card : ℤ) ≤ (d + 1 : ℤ) * (n - 2 * (Nat.clog 2 (d + 2) - 1 : ℤ))

end Audit.A9212
