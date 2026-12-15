import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s10

open Classical in
noncomputable def etaQuad (K : Type) [Field K] (α : K) : ℤ :=
  if α = 0 then 0 else if IsSquare α then 1 else -1

noncomputable def cDDTcount (K : Type) [Field K] (d : ℕ) (c b : K) : ℕ :=
  Set.ncard {x : K | (x + 1) ^ d - c * x ^ d = b}

noncomputable def cSpec (K : Type) [Field K] (d : ℕ) (c : K) (i : ℕ) : ℕ :=
  Set.ncard {b : K | cDDTcount K d c b = i}

noncomputable def frobeniusTrace (K : Type) [Field K] [Fintype K] (c : K) : ℤ :=
  ((Set.ncard {xy : K × K | xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2)} : ℤ) + 1)
    - ((Fintype.card K : ℤ) + 1)

def claim_1 : Prop :=
  ∀ (p n : ℕ) (_ : p.Prime) (_ : Odd p) (_ : 1 ≤ n)
    (K : Type) [Field K] [Fintype K] [CharP K p] (_ : Fintype.card K = p ^ n)
    (c : K), c ≠ 0 → c ≠ 1 → c ≠ -1 →
    etaQuad K (-1) = -1 → etaQuad K (1 - c ^ 2) = 1 →
    let d : ℕ := (p ^ n + 1) / 2
    let q : ℚ := ((p ^ n : ℕ) : ℚ)
    let a : ℚ := (frobeniusTrace K c : ℚ)
    ((cSpec K d c 0 : ℚ) = (3 * q + a - 3) / 8) ∧
    ((cSpec K d c 1 : ℚ) = (q - a + 1) / 4) ∧
    ((cSpec K d c 2 : ℚ) = (3 * q + a + 1) / 8)

end Audit.A3774s10
