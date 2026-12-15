import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3269s48

def paperR1 (p q k : ℕ) : ℤ :=
  -((-1 : ℤ) ^ (k / p)) * (Nat.choose (q / p - 1) (k / p) : ℤ)

def paperR2 (p q k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), paperR1 p q j

def paperS (p q k : ℕ) (b : ℕ) : ℤ :=
  ∑ i ∈ (Finset.range (k + 1)).filter (fun i => i % p = b % p),
    paperR1 p q i

def claim_1 : Prop :=
  ∀ (p q k b m : ℕ),
    p.Prime →
    q = p ^ (m + 1) →
    p < q →
    k ≤ q →
    paperR2 p q k - (q : ℤ) * paperS p q k b ≤
      ((q : ℤ) - p) * (Nat.choose (q / p - 1) (k / p) : ℤ)

end Audit.A3269s48
