import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s11

open scoped Classical in
noncomputable def etaQuad {K : Type*} [Field K] (α : K) : ℤ :=
  if α = 0 then 0 else if IsSquare α then 1 else -1

def claim_1 : Prop :=
  ∀ (p n : ℕ) (_hp : Nat.Prime p) (_hpodd : Odd p) (_hn : 1 ≤ n)
    (K : Type) [Field K] [Fintype K] [CharP K p] (_hcard : Fintype.card K = p ^ n)
    (c : K) (_hc0 : c ≠ 0) (_hc1 : c ≠ 1) (_hcm1 : c ≠ -1)
    (_hetam1 : etaQuad (-1 : K) = -1)
    (_h1mc : etaQuad (1 - c) = 1) (_h1pc : etaQuad (1 + c) = -1),
    let d : ℕ := (p ^ n + 1) / 2
    let omega : ℕ → ℕ := fun i =>
      Set.ncard {b : K | Set.ncard {x : K | (x + 1) ^ d - c * x ^ d = b} = i}
    let aFrob : ℤ :=
      ((Set.ncard {xy : K × K | xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2)} : ℤ) + 1)
        - ((p : ℤ) ^ n + 1)
    (omega 0 : ℚ) = (3 * (p : ℚ) ^ n + (aFrob : ℚ) - 21) / 8 ∧
    (omega 1 : ℚ) = ((p : ℚ) ^ n - (aFrob : ℚ) + 1) / 4 ∧
    (omega 2 : ℚ) = (3 * (p : ℚ) ^ n + (aFrob : ℚ) + 19) / 8

end Audit.A3774s11
