import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s12

open Classical in
noncomputable def ηq {K : Type*} [CommRing K] (a : K) : ℤ :=
  if a = 0 then 0 else if IsSquare a then 1 else -1

noncomputable def cDDTEntry {K : Type*} [Field K] (d : ℕ) (c b : K) : ℕ :=
  Set.ncard {x : K | (x + 1) ^ d - c * x ^ d = b}

noncomputable def cOmega {K : Type*} [Field K] (d : ℕ) (c : K) (i : ℕ) : ℕ :=
  Set.ncard {b : K | cDDTEntry d c b = i}

noncomputable def curveCard {K : Type*} [Field K] (c : K) : ℕ :=
  Set.ncard {xy : K × K | xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2)} + 1

noncomputable def frobeniusTrace {K : Type*} [Field K] [Fintype K] (c : K) : ℤ :=
  (curveCard c : ℤ) - ((Fintype.card K : ℤ) + 1)

def claim_1 : Prop :=
  ∀ (p n : ℕ) (K : Type*) [Field K] [Fintype K],
    p.Prime → Odd p → 1 ≤ n → Fintype.card K = p ^ n →
    ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 →
      ηq (-1 : K) = -1 → ηq (1 - c) = -1 → ηq (1 + c) = 1 →
      ((cOmega ((p ^ n + 1) / 2) c 0 : ℚ)
        = (3 * (p : ℚ) ^ n + (frobeniusTrace c : ℚ) + 3
            + 4 * (ηq (2 : K) : ℚ)) / 8) ∧
      ((cOmega ((p ^ n + 1) / 2) c 1 : ℚ)
        = ((p : ℚ) ^ n - (frobeniusTrace c : ℚ) + 1) / 4) ∧
      ((cOmega ((p ^ n + 1) / 2) c 2 : ℚ)
        = (3 * (p : ℚ) ^ n + (frobeniusTrace c : ℚ) - 5
            - 4 * (ηq (2 : K) : ℚ)) / 8)

end Audit.A3774s12
