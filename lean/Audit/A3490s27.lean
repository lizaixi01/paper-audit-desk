import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s27

def additiveTupleCount {V : Type*} [AddCommGroup V]
    (S : Finset V) (m : ℕ) : ℕ :=
  (S.product (S.product (S.product (S.product S)))).card

def claim_1 : Prop :=
  ∀ (n m : ℕ), 1 < m →
    ∃ C_m : ℝ, 0 < C_m ∧
      ∀ (S : Finset (Fin n → ZMod 3)) (d k : ℕ),
        S.card = d →
        Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (S : Set (Fin n → ZMod 3))) = d - k →
          (additiveTupleCount S m : ℝ) ≤ C_m * (k : ℝ) ^ (2 * m)

end Audit.A3490s27
