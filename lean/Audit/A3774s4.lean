import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s4

open scoped Classical in
noncomputable def eta {K : Type*} [Field K] (a : K) : ℤ :=
  if a = 0 then 0 else if IsSquare a then 1 else -1

open scoped Classical in
noncomputable def frobeniusTrace {K : Type*} [Field K] [Fintype K] (c : K) : ℤ :=
  (Fintype.card {xy : K × K // xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2)} : ℤ)
    - (Fintype.card K : ℤ)

open scoped Classical in
noncomputable def cSpecCount {K : Type*} [Field K] [Fintype K] (c : K) (d i : ℕ) : ℕ :=
  Fintype.card {b : K // Fintype.card {x : K // (x + 1) ^ d - c * x ^ d = b} = i}

def claim_1 : Prop :=
  ∀ (p n : ℕ), p.Prime → Odd p → 1 ≤ n →
    ∀ (K : Type*) [Field K] [Fintype K] [CharP K p], Fintype.card K = p ^ n →
      ∀ (c : K), c ≠ 0 → c ≠ 1 → c ≠ -1 →
        eta (-1 : K) = 1 → eta (1 - c ^ 2) = 1 →
          (cSpecCount c ((p ^ n + 1) / 2) 0 : ℤ)
              = ((p ^ n : ℤ) + frobeniusTrace c + 5) / 8 ∧
          (cSpecCount c ((p ^ n + 1) / 2) 1 : ℤ)
              = (3 * (p ^ n : ℤ) - frobeniusTrace c - 5) / 4 ∧
          (cSpecCount c ((p ^ n + 1) / 2) 2 : ℤ)
              = ((p ^ n : ℤ) + frobeniusTrace c + 5) / 8

end Audit.A3774s4
