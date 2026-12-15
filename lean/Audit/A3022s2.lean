import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3022s2

def CohenMacaulayCond (R : Type) [CommRing R] : Prop :=
  ringKrullDim R = 1

def PrimaryCond (R : Type) [CommRing R] (m I : Ideal R) : Prop :=
  ∃ n : ℕ, m ^ n ≤ I ∧ I ≤ m

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] (m I : Ideal R) (a : R),
    m.IsMaximal →
    ringKrullDim R = 1 →
    CohenMacaulayCond R →
    PrimaryCond R m I →
    a ∈ I →
    a ≠ 0 →
    (∃ r₀ : ℕ, I ^ (r₀ + 1) = Ideal.span {a} * I ^ r₀) →
    ∀ (r : ℕ),
      I ^ (r + 1) = Ideal.span {a} * I ^ r →
      (∀ n : ℕ, I ^ (n + 1) = Ideal.span {a} * I ^ n → r ≤ n) →
      ∀ (mu : Ideal R → ℤ) (muIQ : ℤ) (ell : Ideal R → ℤ) (e0 e1 : ℤ),
        0 < e0 →
        (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ell (I ^ (n + 1)) = e0 * ((n : ℤ) + 1) - e1) →
        ((r : ℤ) ≤ e1 ∧
          muIQ = mu I - 1 ∧
          muIQ ≤ ell (Ideal.span {a}) - ell I ∧
          ell (Ideal.span {a}) - ell I = e0 - ell I ∧
          ell (Ideal.span {a}) - ell I ≤ e1 ∧
          ((muIQ = ell (Ideal.span {a}) - ell I) ↔ m * I ≤ Ideal.span {a}) ∧
          ((m * I ≤ Ideal.span {a}) ↔ m * I = m * Ideal.span {a}) ∧
          ((ell (Ideal.span {a}) - ell I = e1) ↔ I ^ 2 = Ideal.span {a} * I))

end Audit.A3022s2
