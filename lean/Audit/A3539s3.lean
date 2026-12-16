import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3539s3

def claim_1 : Prop :=
  ∀ (p e r m n : ℕ) [Fact p.Prime], 0 < e → Nat.Prime r → 0 < m → 0 < n →
    Polynomial.cyclotomic (m * r ^ n) (GaloisField p e) =
      (Polynomial.cyclotomic (m * r) (GaloisField p e)).comp
        (Polynomial.X ^ (r ^ (n - 1)))

end Audit.A3539s3
