import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s8

noncomputable def phi_val : ℝ := (1 + Real.sqrt 5) / 2

noncomputable def Pnum (n k : ℕ) : ℕ :=
  Nat.card {s : Setoid (Fin n) // Nat.card (Quotient s) = k ∧ ∀ q : Quotient s, 2 ≤ Nat.card {x : Fin n // Quotient.mk s x = q}}

def Pnk_product (n k : ℕ) : ℤ :=
  ∏ j ∈ Finset.range k, ((n : ℤ) - (2 * (j : ℤ) + 1))

def claim_1 : Prop :=
  ∀ n k : ℕ, ∀ lam : ℝ,
    phi_val ≤ lam →
      (Pnum n k : ℝ) ≤ lam ^ n * (Pnk_product n k : ℝ)

end Audit.A3370s8
