import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s6

open Classical in
noncomputable def quadChar (K : Type*) [Field K] (a : K) : ℤ :=
  if a = 0 then 0 else if IsSquare a then 1 else -1

open Classical in
noncomputable def cDeltaCount (K : Type*) [Field K] [Fintype K] (d : ℕ) (c b : K) : ℕ :=
  Fintype.card {x : K // (x + 1) ^ d - c * x ^ d = b}

open Classical in
noncomputable def cOmegaCount (K : Type*) [Field K] [Fintype K] (d : ℕ) (c : K) (i : ℕ) : ℕ :=
  Fintype.card {b : K // cDeltaCount K d c b = i}

open Classical in
noncomputable def curveCard (K : Type*) [Field K] [Fintype K] (c : K) : ℕ :=
  Fintype.card {xy : K × K // xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2)} + 1

def claim_1 : Prop :=
  ∀ (p n : ℕ) (_ : p.Prime) (_ : Odd p) (_ : 1 ≤ n)
    (K : Type*) [Field K] [Fintype K] (_ : Fintype.card K = p ^ n) (c : K)
    (_ : c ≠ 0) (_ : c ≠ 1) (_ : c ≠ -1)
    (_ : quadChar K (-1) = 1) (_ : quadChar K (1 - c) = -1) (_ : quadChar K (1 + c) = 1),
    let d : ℕ := (p ^ n + 1) / 2
    let q : ℚ := ((p ^ n : ℕ) : ℚ)
    let A : ℚ := (curveCard K c : ℚ) - (q + 1)
    let w : ℕ → ℚ := fun i => (cOmegaCount K d c i : ℚ)
    let e2 : ℚ := (quadChar K (2 : K) : ℚ)
    let ec : ℚ := (quadChar K c : ℚ)
    w 1 = (q + A + 1) / 4 +
        (if quadChar K (2 : K) = 1 ∧ quadChar K c = 1 then 0
         else if quadChar K c = -1 then 1 else 2) ∧
    w 2 = (q - A - 7) / 4 ∧
    w 3 = (if quadChar K (2 : K) = 1 ∧ quadChar K c = 1 then 2
           else if quadChar K c = -1 then 1 else 0) ∧
    w 4 = (q + A - 3 + 4 * e2 * (1 + ec)) / 16 ∧
    w 0 = q - (w 1 + w 2 + w 3 + w 4)

end Audit.A3774s6
