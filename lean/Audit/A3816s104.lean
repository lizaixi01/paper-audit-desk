import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s104

open scoped BigOperators

def l2 (n : ℕ) : Set (Fin n → ℝ) := {x | ∑ i, (x i)^2 = 1}
def l3 (n : ℕ) : Set (Fin n → ℝ) := {x | ∑ i, |x i|^3 = 1}
def cubes (n : ℕ) : Set (Fin n → ℝ) := {x | ∑ i, (x i)^3 = 1}
def algebraic {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℝ, S = {x | MvPolynomial.eval x p = 0}
def claim_1 : Prop :=
  ∀ n : ℕ, IsCompact (l2 n) ∧ algebraic (l2 n) ∧ IsCompact (l3 n) ∧ algebraic (cubes n)

end Audit.A3816s104
