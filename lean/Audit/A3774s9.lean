import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s9

noncomputable def cSpectrumCount (K : Type) [Field K] [Fintype K] (c : K) (d i : ℕ) : ℕ :=
  Set.ncard {b : K | Set.ncard {x : K | (x + 1) ^ d - c * x ^ d = b} = i}

def abSum (a b : ℤ) (n : ℕ) : ℝ :=
  (((a : ℂ) + (b : ℂ) * Complex.I) ^ n + ((a : ℂ) - (b : ℂ) * Complex.I) ^ n).re

def claim_1 : Prop :=
  ∀ (p n : ℕ) (a b : ℤ) (K : Type) [Field K] [Fintype K] (c : K),
    Nat.Prime p →
    1 ≤ n →
    Odd n →
    p % 4 = 1 →
    p % 8 = 5 →
    (p : ℤ) = a ^ 2 + b ^ 2 →
    Even b →
    (a + b) % 4 = 1 →
    Fintype.card K = p ^ n →
    c ^ 2 = -1 →
    let d := (p ^ n + 1) / 2
    (cSpectrumCount K c d 0 : ℝ)
      = (7 * (p ^ n : ℝ) - abSum a b n - 5) / 16 ∧
    (cSpectrumCount K c d 1 : ℝ)
      = ((p ^ n : ℝ) + abSum a b n + 5) / 4 ∧
    (cSpectrumCount K c d 2 : ℝ)
      = ((p ^ n : ℝ) - abSum a b n - 7) / 4 ∧
    cSpectrumCount K c d 3 = 1 ∧
    (cSpectrumCount K c d 4 : ℝ)
      = ((p ^ n : ℝ) + abSum a b n - 3) / 16

end Audit.A3774s9
