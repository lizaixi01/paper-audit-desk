import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s7

noncomputable def cDeltaEntry (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (c b : F) : ℕ :=
  (Finset.univ.filter fun x : F => (x + 1) ^ d - c * x ^ d = b).card

noncomputable def comega (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (c : F) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun b : F => cDeltaEntry F d c b = i).card

def claim_1 : Prop :=
  ∀ (p n : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    p.Prime →
    1 ≤ n →
    (p % 4 = 1 ∨ (p % 4 = 3 ∧ Even n)) →
    Fintype.card F = p ^ n →
    Even n →
    (p % 8 = 3 ∨ p % 8 = 7) →
    ∀ c : F, c ^ 2 = -1 →
    let d := (p ^ n + 1) / 2
    let q := (p : ℤ) ^ n
    let t := (-p : ℤ) ^ (n / 2)
    (comega F d c 0 : ℤ) = (q + 2 * t + 5) / 8 ∧
      (comega F d c 1 : ℤ) = (3 * q - 2 * t - 5) / 4 ∧
      (comega F d c 2 : ℤ) = (q + 2 * t + 5) / 8

end Audit.A3774s7
