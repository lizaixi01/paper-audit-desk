import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912s3

def chi3 (k : ℤ) : ℤ :=
  if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else -1

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (q : ℕ) (r : ℕ),
    q = Fintype.card F →
    0 < r →
    Nat.Prime (ringChar F) →
    q = (ringChar F) ^ r →
    Odd q →
    q % 3 = 2 →
    let G : Polynomial F :=
      Polynomial.C 1 +
        Polynomial.C ((3 : F)⁻¹) *
          (∑ k ∈ Finset.Icc 2 (q - 2),
            Polynomial.C ((chi3 (k : ℤ) + chi3 (1 - (k : ℤ)) : ℤ) : F) *
              Polynomial.X ^ (k - 1)) +
        Polynomial.C ((3 : F)⁻¹) * Polynomial.X ^ (q - 2) -
        Polynomial.C ((2 : F) * (3 : F)⁻¹) * Polynomial.X ^ (q - 1)
    ∀ x : F,
      ((Polynomial.X ^ 2 + Polynomial.X + 1) ^ (q - 2)).eval x = G.eval x

end Audit.A3912s3
