import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s12

open Classical in
noncomputable def quadChar (K : Type*) [Field K] (a : K) : ℤ :=
  if a = 0 then 0 else if IsSquare a then 1 else -1

open Classical in
noncomputable def curvePoints (K : Type*) [Field K] [Fintype K] (c : K) : ℕ :=
  Fintype.card {xy : K × K // xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2)} + 1

open Classical in
noncomputable def cDDT (K : Type*) [Field K] [Fintype K] (d : ℕ) (c b : K) : ℕ :=
  Fintype.card {x : K // (x + 1) ^ d - c * x ^ d = b}

open Classical in
noncomputable def cSpec (K : Type*) [Field K] [Fintype K] (d : ℕ) (c : K) (i : ℕ) : ℕ :=
  Fintype.card {b : K // cDDT K d c b = i}

def claim_1 : Prop :=
  ∀ (p n : ℕ), p.Prime → Odd p → 1 ≤ n →
    ∀ (K : Type*) [Field K] [Fintype K] [CharP K p], Fintype.card K = p ^ n →
      ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 →
        quadChar K (-1) = -1 → quadChar K (1 - c) = -1 → quadChar K (1 + c) = 1 →
        (cSpec K ((p ^ n + 1) / 2) c 0 : ℚ)
            = (3 * (p : ℚ) ^ n + ((curvePoints K c : ℚ) - ((p : ℚ) ^ n + 1)) + 3
                + 4 * (quadChar K (2 : K) : ℚ)) / 8 ∧
        (cSpec K ((p ^ n + 1) / 2) c 1 : ℚ)
            = ((p : ℚ) ^ n - ((curvePoints K c : ℚ) - ((p : ℚ) ^ n + 1)) + 1) / 4 ∧
        (cSpec K ((p ^ n + 1) / 2) c 2 : ℚ)
            = (3 * (p : ℚ) ^ n + ((curvePoints K c : ℚ) - ((p : ℚ) ^ n + 1)) - 5
                - 4 * (quadChar K (2 : K) : ℚ)) / 8

end Audit.A3774s12
