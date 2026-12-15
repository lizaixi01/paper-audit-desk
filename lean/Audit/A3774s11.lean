import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s11

open Classical in
noncomputable def etaChar (K : Type*) [Field K] (a : K) : ℤ :=
  if a = 0 then 0 else if IsSquare a then 1 else -1

noncomputable def cDDTEntry (K : Type*) [Field K] [Fintype K] (d : ℕ) (c b : K) : ℕ :=
  Set.ncard {x : K | (x + 1) ^ d - c * x ^ d = b}

noncomputable def cSpectrum (K : Type*) [Field K] [Fintype K] (d : ℕ) (c : K) (i : ℕ) : ℕ :=
  Set.ncard {b : K | cDDTEntry K d c b = i}

noncomputable def curveCard (K : Type*) [Field K] [Fintype K] (c : K) : ℕ :=
  Set.ncard {xy : K × K | xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2)} + 1

noncomputable def frobeniusTrace (K : Type*) [Field K] [Fintype K] (c : K) : ℤ :=
  (curveCard K c : ℤ) - ((Fintype.card K : ℤ) + 1)

def claim_1 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → Odd p → 1 ≤ n →
    ∀ (K : Type*) [Field K] [Fintype K] [CharP K p], Fintype.card K = p ^ n →
      ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 →
        etaChar K (-1) = -1 → etaChar K (1 - c) = 1 → etaChar K (1 + c) = -1 →
        let d := (p ^ n + 1) / 2
        let A : ℚ := ((frobeniusTrace K c : ℚ))
        let q : ℚ := ((p : ℚ) ^ n)
        (cSpectrum K d c 0 : ℚ) = (3 * q + A - 21) / 8 ∧
        (cSpectrum K d c 1 : ℚ) = (q - A + 1) / 4 ∧
        (cSpectrum K d c 2 : ℚ) = (3 * q + A + 19) / 8

end Audit.A3774s11
