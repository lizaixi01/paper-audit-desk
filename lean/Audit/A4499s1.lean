import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4499s1

open scoped ComplexConjugate

def claim_1 : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℂ),
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, v i * conj (v (σ i))) =
      (n.factorial : ℂ) * ∏ i : Fin n, (↑(‖v i‖ ^ 2) : ℂ)

end Audit.A4499s1
