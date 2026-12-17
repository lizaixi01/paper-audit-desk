import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4197s13

noncomputable def pairCodeGenerator (p r1 r2 r3 : ℕ) (ω : ZMod p) : Polynomial (ZMod p) :=
  (Polynomial.X - Polynomial.C (1 : ZMod p)) ^ r1 *
  (Polynomial.X - Polynomial.C ω) ^ r2 *
  (Polynomial.X - Polynomial.C (ω ^ 2)) ^ r3

noncomputable def pairCyclicCode (p r1 r2 r3 : ℕ) (ω : ZMod p) : Set (Polynomial (ZMod p)) :=
  {c | c.natDegree < 3 * p ∧
    ∃ q h : Polynomial (ZMod p),
      c - pairCodeGenerator p r1 r2 r3 ω * q =
        (Polynomial.X ^ (3 * p) - 1) * h}

noncomputable def symbolPairWeight (p : ℕ) (c : Polynomial (ZMod p)) : ℕ :=
  ((Finset.range (3 * p)).filter fun i =>
    c.coeff i ≠ 0 ∨ c.coeff ((i + 1) % (3 * p)) ≠ 0).card

def hasSymbolPairDistance (p r1 r2 r3 d : ℕ) (ω : ZMod p) : Prop :=
  (∀ c : Polynomial (ZMod p),
    c ∈ pairCyclicCode p r1 r2 r3 ω → c ≠ 0 →
      d ≤ symbolPairWeight p c) ∧
  ∃ c : Polynomial (ZMod p),
    c ∈ pairCyclicCode p r1 r2 r3 ω ∧ c ≠ 0 ∧
      symbolPairWeight p c = d

/-- Proposition C_{rr2}: the printed pair distance under either parameter condition. -/
def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    5 ≤ p → p % 3 = 1 →
    ∀ ω : ZMod p, ω ^ 3 = 1 → ω ≠ 1 →
    ∀ r1 r2 r3 : ℕ, r1 ≤ p - 1 → r2 ≤ p - 1 → r3 ≤ p - 1 →
      ((4 ≤ r1 ∧ r1 ≤ p - 1 ∧ r2 = 2 ∧ r3 = 2) ∨
       (r1 = 4 ∧ 4 ≤ r2 + r3 ∧ r2 + r3 ≤ 8)) →
      hasSymbolPairDistance p r1 r2 r3 10 ω

end Audit.A4197s13
