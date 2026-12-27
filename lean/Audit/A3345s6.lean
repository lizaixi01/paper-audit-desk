import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3345s6

noncomputable def paperQ : RatFunc ℚ := RatFunc.X

noncomputable def paperH (n : ℕ) : RatFunc ℚ :=
  Finset.prod (Finset.range n) (fun j => (1 + paperQ ^ (j + 1)) / (1 - paperQ ^ (j + 1)))

noncomputable def paperF2 (n k : ℕ) : RatFunc ℚ :=
  ((2 * (-(paperQ ^ (n + 1))) ^ k) / (1 + paperQ ^ k)) * (paperH k / paperH n)

noncomputable def paperG2 (n k : ℕ) : RatFunc ℚ :=
  (((-(paperQ ^ (n + 1))) * (1 + paperQ ^ k)) / (1 + paperQ ^ (n + 1))) * paperF2 n k

noncomputable def paperG2Prev (n k : ℕ) : RatFunc ℚ :=
  if k = 0 then 0 else paperG2 n (k - 1)

def claim_1 : Prop :=
  ∀ (n k : ℕ), k ≤ n + 1 →
    paperF2 (n + 1) k - paperF2 n k = paperG2 n k - paperG2Prev n k

end Audit.A3345s6
