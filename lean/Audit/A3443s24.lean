import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s24

structure Codeword where
  weight : Nat
  isZero : Prop

structure CyclicCode where
  fieldSize : Nat
  length : Nat
  dimension : Nat
  generatorIndex : Nat
  words : Set Codeword
  cyclic : Prop
  irreducible : Prop

def HammingWeight (c : Codeword) : ℝ :=
  c.weight

def MultiplicativeOrder (q n k : Nat) : Prop :=
  0 < k ∧
  Nat.Coprime q n ∧
  n ∣ q ^ k - 1 ∧
  ∀ j : ℕ, 0 < j ∧ j < k → ¬ n ∣ q ^ j - 1

def claim_1 : Prop :=
  ∀ (p q r s m N n N₁ m₀ : ℕ)
    (C : CyclicCode),
    Nat.Prime p ∧
    0 < s ∧
    0 < m ∧
    q = p ^ s ∧
    r = q ^ m ∧
    1 < N ∧
    N ∣ r - 1 ∧
    n = (r - 1) / N ∧
    N₁ = Nat.gcd ((r - 1) / (q - 1)) N ∧
    MultiplicativeOrder q n m₀ ∧
    C.fieldSize = q ∧
    C.length = (q ^ m - 1) / N ∧
    C.dimension = m₀ ∧
    C.generatorIndex = N ∧
    C.cyclic ∧
    C.irreducible ∧
    (∀ c : Codeword, c ∈ C.words → ¬ c.isZero →
      (q - 1 : ℝ) *
          ⌈((r : ℝ) - ⌊((N₁ : ℝ) - 1) * Real.sqrt (r : ℝ)⌋) /
            ((q : ℝ) * (N : ℝ))⌉ ≤
        HammingWeight c ∧
      HammingWeight c ≤
        (q - 1 : ℝ) *
          ⌊((r : ℝ) + ⌊((N₁ : ℝ) - 1) * Real.sqrt (r : ℝ)⌋) /
            ((q : ℝ) * (N : ℝ))⌋) →
    N₁ * (N₁ - 1) < r → m₀ = m

end Audit.A3443s24
