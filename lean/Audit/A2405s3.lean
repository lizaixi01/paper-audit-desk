import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2405s3

def kStarDegree (k n : ℕ) (i : Fin n) : ℕ :=
  if i.val < k then n - k else k

def prod2Star (k n : ℕ) : ℕ :=
  ∏ i : Fin n, (kStarDegree k n i) ^ (kStarDegree k n i)

def claim_1 : Prop :=
  ∀ (k n : ℕ), 0 < k → k < n →
    prod2Star k n = (n - k) ^ (k * (n - k)) * k ^ (k * (n - k))

end Audit.A2405s3
