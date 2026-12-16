import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s5

def claim_1 : Prop :=
  ∀ (n k d pc : ℕ) [Fact pc.Prime], 0 < k → k < d → d < n →
    ∀ (K : Type*) [Field K] [Algebra (ZMod pc) K]
      (pSeq : Fin n → ℕ)
      (hpPrime : ∀ i, Nat.Prime (pSeq i))
      (hpCongr : ∀ i, pSeq i ≡ 1 [MOD d + 1 - k])
      (hpStrictMono : StrictMono pSeq)
      (hpMin : ∀ q i, Nat.Prime q → q ≡ 1 [MOD d + 1 - k] → q < pSeq i →
        ∃ j, j ≤ i ∧ pSeq j = q)
      (alpha : Fin n → K)
      (halphaDeg : ∀ i,
        Module.finrank (ZMod pc) ↥(IntermediateField.adjoin (ZMod pc) {alpha i}) = pSeq i)
      (hFdeg :
        Module.finrank (ZMod pc) ↥(IntermediateField.adjoin (ZMod pc) (Set.range alpha)) =
          ∏ i, pSeq i)
      (hKdeg :
        Module.finrank ↥(IntermediateField.adjoin (ZMod pc) (Set.range alpha)) K =
          d + 1 - k),
      Module.finrank (ZMod pc) K = (d + 1 - k) * ∏ i, pSeq i

end Audit.A3416s5
