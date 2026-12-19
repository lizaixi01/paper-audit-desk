import Mathlib
import Audit.A1941

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8224

open Audit.A1941

-- The periodic extension satisfies 4q ≤ ω(x) ≤ 4q+6,
-- where q = (x-1)/4 with Euclidean division. These bounds show
-- that the two finite searches in the examples lose no entries.
theorem windowBounds (x : ℤ) :
    4*((x-1)/4) ≤ omegaWindow x ∧ omegaWindow x ≤ 4*((x-1)/4)+6 := by
  unfold omegaWindow wEntry
  split_ifs <;> omega

theorem prove_claim_1 : Audit.A1941.claim_1 := by
  refine ⟨by decide,⟨by decide,?_⟩,by decide,?_⟩
  · intro x hx
    unfold omegaWindow wEntry
    split_ifs <;> omega
  · intro i j lo hi hj
    have := windowBounds i
    have := windowBounds j
    omega

theorem prove_claim_2 : Audit.A1941.claim_2 := by
  refine ⟨by decide,by decide,?_⟩
  intro a r k _ _ _ _ _ eq
  unfold invWindow at eq
  split_ifs at eq <;> omega

end Sub.S8224
