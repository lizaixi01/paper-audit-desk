import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3232s23

def cEven (N : ℕ) : ℕ :=
  2 ^ (N - 3) + 2 ^ (N / 2 - 2)

def cOdd (N : ℕ) : ℕ :=
  2 ^ (N - 3) + 2 ^ ((N - 1) / 2 - 1)

def cN (N : ℕ) : ℕ :=
  if N % 2 = 0 then cEven N else cOdd N

def claim_1 : Prop :=
  ∀ N : ℕ, cN N = 2 ^ (N - 3) + 2 ^ ((N - 1) / 2 - 2 + N % 2)

end Audit.A3232s23
