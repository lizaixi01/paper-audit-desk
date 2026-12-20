import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8934

noncomputable def primeAt (n : ℕ) : ℕ := Nat.nth Nat.Prime n

def infinitelyOftenBelow (f : ℕ → ℝ) (bound : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Set.Infinite {n : ℕ | f n ≤ bound + ε}

def claim_1 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ C : ℝ, 0 < C ∧
    infinitelyOftenBelow
      (fun n : ℕ => ((primeAt (n + m) - primeAt n : ℕ) : ℝ))
      (C * (m : ℝ) ^ 3 * Real.exp (4 * (m : ℝ)))

def claim_2 : Prop :=
  infinitelyOftenBelow
    (fun n : ℕ => ((primeAt (n + 1) - primeAt n : ℕ) : ℝ))
    600

end Audit.A8934
