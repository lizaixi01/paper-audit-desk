import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2489s7

def valuationAtThree (i : ℕ) : ℕ :=
  padicValNat 3 i

def claim_1 : Prop :=
  ∀ (k m q : ℕ),
    (∃ p n : ℕ, 0 < n ∧ Nat.Prime p ∧ q = p ^ n) →
    0 < k →
    q % 3 ≠ 0 →
    0 < m →
    m % 2 = 0 →
    (∀ (F : Type) [Field F] [Fintype F],
      Nat.card F = q ^ m →
      let f : F → F := fun x =>
        x + x ^ ((k * q ^ (m / 2) - (k - 1) : ℕ) : ℤ) +
          x ^ (((k + 1) - k * q ^ (m / 2) : ℕ) : ℤ)
      Function.Bijective f ↔
        m % 4 = 0 ∨
        q % 3 = 1 ∨
        (m % 4 = 2 ∧ q % 3 = 2 ∧
          valuationAtThree k ≥ valuationAtThree (q ^ (m / 2) + 1)))

end Audit.A2489s7
