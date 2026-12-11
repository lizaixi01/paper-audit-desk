import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A2396

def step (mu m x : ℕ) : ℕ := (mu*x*(x+1))%m

def orbit (mu m x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => step mu m (orbit mu m x n)

def periodicFrom (mu m x b : ℕ) : Prop :=
  ∃ p : ℕ, 0<p ∧ ∀ t : ℕ, b≤t → orbit mu m x (t+p)=orbit mu m x t


def claim_1 : Prop :=
  ∀ mu n x : Nat, 0 < n → x < 3^n →
    (x%3=0 → periodicFrom mu (3^n) x 0) ∧
    (x%3=2 → periodicFrom mu (3^n) x 1 ∧ ¬ periodicFrom mu (3^n) x 0) ∧
    (x%3=1 → periodicFrom mu (3^n) x 2 ∧
      ∀ b : Nat, b<2 → ¬ periodicFrom mu (3^n) x b)

end Audit.A2396
