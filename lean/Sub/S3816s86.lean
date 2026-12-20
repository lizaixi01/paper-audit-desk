import Mathlib
import Audit.A3816
import Audit.A3816s86

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s86

open scoped BigOperators

theorem solution : Audit.A3816.claim_86 ↔ Audit.A3816s86.claim_1 := by
  unfold Audit.A3816.claim_86 Audit.A3816s86.claim_1
  unfold Audit.A3816.hlPrintedBinomialPolynomial
  have eq (R : Type) [CommSemiring R] (n : ℕ) (x y : R) :
      (∑ k ∈ Finset.range (n+1), (n.choose k : R)*x^(n-k)*y^k) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : R)*y^k*x^(n-k) := by
    apply Finset.sum_congr rfl
    intro k hk
    ring
  constructor
  · intro h R RR n x y
    rw [eq]
    simpa only [add_comm y x] using h R n y x
  · intro h R RR n x y
    rw [← eq R n y x]
    simpa only [add_comm y x] using h R n y x

end Sub.S3816s86
