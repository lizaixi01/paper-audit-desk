import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s7

noncomputable def powerMap (p m k : ℕ) [Fact p.Prime] (x : GaloisField p (2 * m)) : GaloisField p (2 * m) :=
  x ^ (k * (p ^ m - 1))

noncomputable def diffCount (p m k : ℕ) [Fact p.Prime] (a b : GaloisField p (2 * m)) : ℕ :=
  Nat.card {x : GaloisField p (2 * m) // powerMap p m k (x + a) - powerMap p m k x = b}

noncomputable def omegaCount (p m k i : ℕ) [Fact p.Prime] : ℕ :=
  Nat.card {b : GaloisField p (2 * m) // diffCount p m k 1 b = i}

def locallyAPN (p m k : ℕ) [Fact p.Prime] : Prop :=
  (∃ b : GaloisField p (2 * m), b ^ p ≠ b ∧ diffCount p m k 1 b = 2) ∧
    ∀ b : GaloisField p (2 * m), b ^ p ≠ b → diffCount p m k 1 b ≤ 2

def claim_1 : Prop :=
  ∀ (p m k : ℕ) [Fact p.Prime], p.Prime → Odd p → 0 < m → 0 < k →
    Nat.gcd k (p ^ m + 1) = 1 →
    (p ^ m % 3 = 2 →
      locallyAPN p m k ∧
      (omegaCount p m k 0 : ℤ) = (((p ^ m : ℤ) ^ 2 - 1) / 2 - ((p ^ m : ℤ) - 1)) ∧
      (omegaCount p m k 1 : ℤ) = 3 * ((p ^ m : ℤ) - 1) ∧
      (omegaCount p m k 2 : ℤ) = (((p ^ m : ℤ) ^ 2 - 1) / 2 - 2 * (p ^ m : ℤ)) ∧
      (omegaCount p m k 3 : ℤ) = 2 ∧
      (omegaCount p m k (p ^ m - 2) : ℤ) = 1) ∧
    (¬ (p ^ m % 3 = 2) →
      locallyAPN p m k ∧
      (omegaCount p m k 0 : ℤ) = (((p ^ m : ℤ) ^ 2 - 1) / 2 - ((p ^ m : ℤ) + 1)) ∧
      (omegaCount p m k 1 : ℤ) = 3 * (p ^ m : ℤ) - 1 ∧
      (omegaCount p m k 2 : ℤ) = (((p ^ m : ℤ) ^ 2 - 1) / 2 - 2 * ((p ^ m : ℤ) - 1)) ∧
      (omegaCount p m k (p ^ m - 2) : ℤ) = 1)

end Audit.A3394s7
