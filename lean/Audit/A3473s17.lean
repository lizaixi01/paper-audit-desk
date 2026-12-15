import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s17

instance factPrimeThree : Fact (Nat.Prime 3) := ⟨by norm_num⟩

def hammingWeight {n : ℕ} (v : Fin n → ZMod 3) : ℕ :=
  Finset.card (Finset.univ.filter fun i => v i ≠ 0)

noncomputable def codeword (m k : ℕ) (π : GaloisField 3 m) (a b : GaloisField 3 m) :
    Fin (3 ^ m - 1) → ZMod 3 :=
  fun t => Algebra.trace (ZMod 3) (GaloisField 3 m)
    (a * (-π) ^ (t : ℕ) + b * π ^ (((3 ^ k + 1) * (t : ℕ)) / 2))

noncomputable def codeSet (m k : ℕ) (π : GaloisField 3 m) :
    Set (Fin (3 ^ m - 1) → ZMod 3) :=
  {v | ∃ a b : GaloisField 3 m, v = codeword m k π a b}

noncomputable def dualCodeSet (m k : ℕ) (π : GaloisField 3 m) :
    Set (Fin (3 ^ m - 1) → ZMod 3) :=
  {v | ∀ c ∈ codeSet m k π, ∑ i, v i * c i = 0}

def claim_1 : Prop :=
  ∀ m k : ℕ,
    0 < m →
    0 < k →
    Odd (m / Nat.gcd m k) →
    3 ≤ m / Nat.gcd m k →
    Even k →
    Odd (Nat.gcd m k) →
    ∀ π : GaloisField 3 m,
      orderOf π = 3 ^ m - 1 →
      (∃ M : Submodule (ZMod 3) (Fin (3 ^ m - 1) → ZMod 3),
        (↑M : Set (Fin (3 ^ m - 1) → ZMod 3)) = dualCodeSet m k π ∧
        Module.finrank (ZMod 3) M = 3 ^ m - 1 - 2 * m) ∧
      (∀ v ∈ dualCodeSet m k π, v ≠ 0 → 4 ≤ hammingWeight v) ∧
      (∃ v ∈ dualCodeSet m k π, v ≠ 0 ∧ hammingWeight v = 4) ∧
      (∀ D : Submodule (ZMod 3) (Fin (3 ^ m - 1) → ZMod 3),
        Module.finrank (ZMod 3) D = 3 ^ m - 1 - 2 * m →
        ∃ v ∈ D, v ≠ 0 ∧ hammingWeight v ≤ 4)

end Audit.A3473s17
