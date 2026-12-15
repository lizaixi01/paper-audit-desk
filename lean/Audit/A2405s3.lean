import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2405s3

def starAdj (n k : ℕ) (i j : Fin n) : Bool :=
  if i.val < k then
    if j.val < k then
      (if i.val ≠ j.val then true else false)
    else
      true
  else
    (if j.val < k then true else false)

def starDeg (n k : ℕ) (i : Fin n) : ℕ :=
  if i.val < k then n - k else k

def secondMultiplicativeZagrebIndex (n : ℕ) (adj : Fin n → Fin n → Bool)
    (deg : Fin n → ℕ) : ℝ :=
  ∏ v : Fin n, (deg v : ℝ) ^ (deg v)

def claim_1 : Prop :=
  ∀ n k : ℕ, 0 < k ∧ k + 1 ≤ n →
    secondMultiplicativeZagrebIndex n (starAdj n k) (starDeg n k)
      = ((n - k : ℕ) : ℝ) ^ (k * (n - k)) * (k : ℝ) ^ (k * (n - k))

end Audit.A2405s3
