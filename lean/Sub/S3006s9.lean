import Mathlib
import Audit.A3006
import Audit.A3006s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3006s9

open Audit.A3006
open Audit.A3006s9

theorem countPairs (n : ℕ) : chooseTwo n = n.choose 2 := by
  unfold chooseTwo
  rw [Nat.choose_two_right]

theorem sameBlocks (n k : ℕ) : g n k = gval n k := by
  unfold g gval cactusFullBlocks cactusLastBlockSize
  rw [countPairs, countPairs, Nat.add_comm 2]

theorem solution : Audit.A3006.claim_9 ↔ Audit.A3006s9.claim_1 := by
  constructor
  · intro h n k hk hn
    rw [sameBlocks, turanTwoEdges, pow_two]
    exact h k n (by omega) hn
  · intro h k n hk hn
    have e := h n k (by omega) hn
    rw [sameBlocks, turanTwoEdges, pow_two] at e
    exact e

end Sub.S3006s9
