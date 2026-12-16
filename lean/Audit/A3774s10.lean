import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s10

noncomputable def paperEta (K : Type*) [Field K] (x : K) : ℤ := by
  classical
  exact if x = 0 then 0 else if IsSquare x then 1 else -1

noncomputable def paperOmega (K : Type*) [Field K] [Fintype K] (d : ℕ) (c : K) (i : ℕ) : ℕ :=
  Set.ncard {b : K | Set.ncard {x : K | (x + 1) ^ d - c * x ^ d = b} = i}

noncomputable def paperFrobeniusTrace (K : Type*) [Field K] [Fintype K] (c : K) : ℤ :=
  (Set.ncard {xy : K × K | xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2)} : ℤ) + 1
    - ((Fintype.card K : ℤ) + 1)

def claim_1 : Prop :=
  ∀ (p n : ℕ), p.Prime → Odd p → 1 ≤ n →
    ∀ (K : Type*) [Field K] [Fintype K], Fintype.card K = p ^ n →
      ∀ (c : K), c ≠ 0 → c ≠ 1 → c ≠ -1 →
        paperEta K (-1) = -1 → paperEta K (1 - c ^ 2) = 1 →
        (paperOmega K ((p ^ n + 1) / 2) c 0 : ℚ)
            = (3 * (p ^ n : ℚ) + (paperFrobeniusTrace K c : ℚ) - 3) / 8 ∧
        (paperOmega K ((p ^ n + 1) / 2) c 1 : ℚ)
            = ((p ^ n : ℚ) - (paperFrobeniusTrace K c : ℚ) + 1) / 4 ∧
        (paperOmega K ((p ^ n + 1) / 2) c 2 : ℚ)
            = (3 * (p ^ n : ℚ) + (paperFrobeniusTrace K c : ℚ) + 1) / 8

end Audit.A3774s10
