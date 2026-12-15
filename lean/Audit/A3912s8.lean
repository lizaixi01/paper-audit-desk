import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912s8

def chi3 (k : ℤ) : ℤ :=
  if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else -1

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (q : ℕ),
    Fintype.card F = q →
    Odd q →
    q % 3 = 2 →
    (∃ p r : ℕ, p.Prime ∧ 0 < r ∧ q = p ^ r) →
    ∀ (T : Polynomial F),
      let G : Polynomial F :=
        Polynomial.C 1 +
          Polynomial.C ((3 : F)⁻¹) *
            ∑ k ∈ Finset.Icc 2 (q - 2),
              Polynomial.C ((chi3 (k : ℤ) + chi3 (1 - (k : ℤ)) : ℤ) : F) *
                T ^ (((k : ℤ) - 1).toNat) +
          Polynomial.C ((3 : F)⁻¹) * T ^ (q - 2) -
          Polynomial.C (2 * (3 : F)⁻¹) * T ^ (q - 1)
      let H : Polynomial F :=
        G - Polynomial.C (2 * (3 : F)⁻¹) +
          Polynomial.C (2 * (3 : F)⁻¹) * T ^ (q - 1)
      H =
        Polynomial.C ((3 : F)⁻¹) +
          Polynomial.C ((3 : F)⁻¹) *
            ∑ k ∈ Finset.Icc 2 (q - 2),
              Polynomial.C ((chi3 (k : ℤ) + chi3 (1 - (k : ℤ)) : ℤ) : F) *
                T ^ (((k : ℤ) - 1).toNat) +
          Polynomial.C ((3 : F)⁻¹) * T ^ (q - 2)

end Audit.A3912s8
