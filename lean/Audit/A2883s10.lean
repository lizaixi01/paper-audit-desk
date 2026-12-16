import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2883s10

def binomial (n k : ℤ) : ℤ :=
  if 0 ≤ k then
    (∏ t ∈ Finset.range k.toNat, (n - (t : ℤ))) / (k.toNat.factorial : ℤ)
  else 0

def F (k : ℤ) (i j : ℕ) : ℤ :=
  if 0 < k then binomial (k - 1) ((j : ℤ) - i - 1)
  else if i < j then
    (-1 : ℤ) ^ Int.natAbs ((j : ℤ) - i) *
      binomial (-k - 1 + ((j : ℤ) - i)) (-k - 1)
  else
    (-1 : ℤ) ^ Int.natAbs ((i : ℤ) - j - k) *
      binomial ((i : ℤ) - j - 1) (-k)

def A (r : ℕ) (p q : ℕ × ℕ) : ℤ :=
  F ((q.1 : ℤ) - p.1) p.2 q.2

def claim_1 : Prop :=
  ∀ (r : ℕ) (hr : 1 ≤ r),
    (∀ i j : ℕ,
      A r (0, i) (0, j) =
        if j ≤ i then (-1 : ℤ) ^ (i - j) else 0) ∧
    (∀ p q : ℕ × ℕ,
      0 < p.1 → 0 < q.1 →
      p.2 < r - p.1 → q.2 < r - q.1 →
      A r p q = A (r - 1) (p.1 - 1, p.2) (q.1 - 1, q.2))

end Audit.A2883s10
