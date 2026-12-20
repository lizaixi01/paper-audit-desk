import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s75

open scoped BigOperators

noncomputable def permutationPolynomial (n : ℕ) (w : Equiv.Perm (Fin n) → ℤ) :
    MvPolynomial (Fin n × Fin n) ℤ :=
  ∑ p, MvPolynomial.C (w p) * ∏ i, MvPolynomial.X (i,p i)
def claim_1 : Prop :=
  ∀ n : ℕ,
    (permutationPolynomial n (fun _ => 1)).support.card = n.factorial ∧
    (permutationPolynomial n (fun p => (Equiv.Perm.sign p : ℤ))).support.card = n.factorial

end Audit.A3816s75
