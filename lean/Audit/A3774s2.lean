import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s2

open Classical

noncomputable def etaQ {K : Type} [Field K] (x : K) : ℤ :=
  if x = 0 then 0 else if ∃ y : K, y ^ 2 = x then 1 else -1

noncomputable def cdelta {K : Type} [Field K] [Fintype K] (c b : K) : ℕ :=
  Nat.card {x : K // (x + 1) ^ ((Fintype.card K + 1) / 2) - c * x ^ ((Fintype.card K + 1) / 2) = b}

noncomputable def cw {K : Type} [Field K] [Fintype K] (c : K) (i : ℕ) : ℕ :=
  Nat.card {b : K // cdelta c b = i}

def claim_1 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K],
    Nat.Prime p → p ≠ 2 → 1 ≤ n → Fintype.card K = p ^ n →
    let q := p ^ n
    let c : K := -1
    (etaQ (-1 : K) = 1 →
      cw c 0 = (q - 1) / 2 ∧
      cw c 1 = (q - 3) / 2 ∧
      cw c ((q + 3) / 4) = 2) ∧
    (etaQ (-1 : K) = -1 →
      cw c 0 = (3 * q - 5) / 4 ∧
      cw c 2 = (q - 3) / 4 ∧
      cw c ((q + 1) / 4) = 1 ∧
      cw c ((q + 5) / 4) = 1)

end Audit.A3774s2
