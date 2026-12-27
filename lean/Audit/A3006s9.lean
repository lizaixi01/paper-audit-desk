import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s9

def chooseTwo (m : ℕ) : ℕ :=
  m * (m - 1) / 2

def cactusFullBlocks (n k : ℕ) : ℕ :=
  (n - 2) / (2 * k - 1)

def cactusLastBlockSize (n k : ℕ) : ℕ :=
  2 + (n - 2) % (2 * k - 1)

def g (n k : ℕ) : ℕ :=
  cactusFullBlocks n k * chooseTwo (2 * k) +
    chooseTwo (cactusLastBlockSize n k)

def turanTwoEdges (n : ℕ) : ℕ :=
  n ^ 2 / 4

def claim_1 : Prop :=
  ∀ n k : ℕ, 5 ≤ 2 * k + 1 → 4 * k ≤ n →
    g n k < turanTwoEdges n

end Audit.A3006s9
