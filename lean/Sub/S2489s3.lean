import Mathlib
import Audit.A2489
import Audit.A2489s3

set_option autoImplicit false

namespace Sub.S2489s3

theorem solution : Audit.A2489.claim_3 ↔ Audit.A2489s3.claim_1 := by
  have h3 : ¬ Audit.A2489.claim_3 := by
    intro h
    have h1 := h 1 ⟨0, rfl⟩ (by omega) (ZMod 2) (by decide)
    have heq : (0 : ZMod 2) + (0 : ZMod 2) ^ 3 + (0 : ZMod 2) ^ (2 ^ 1 + 2 - 2 ^ ((1 + 3) / 2)) =
        (1 : ZMod 2) + (1 : ZMod 2) ^ 3 + (1 : ZMod 2) ^ (2 ^ 1 + 2 - 2 ^ ((1 + 3) / 2)) := by decide
    have h01 : (0 : ZMod 2) = (1 : ZMod 2) := h1.1 heq
    exact zero_ne_one h01
  have h1s : ¬ Audit.A2489s3.claim_1 := by
    intro h
    have h1 := h 1 ⟨0, rfl⟩ (ZMod 2) (by decide)
    have heq : (0 : ZMod 2) + (0 : ZMod 2) ^ 3 + (0 : ZMod 2) ^ (((2 : ℤ) ^ 1 - (2 : ℤ) ^ ((1 + 3) / 2) + 2).toNat) =
        (1 : ZMod 2) + (1 : ZMod 2) ^ 3 + (1 : ZMod 2) ^ (((2 : ℤ) ^ 1 - (2 : ℤ) ^ ((1 + 3) / 2) + 2).toNat) := by decide
    have h01 : (0 : ZMod 2) = (1 : ZMod 2) := h1.1 heq
    exact zero_ne_one h01
  exact ⟨fun h => absurd h h3, fun h => absurd h h1s⟩

end Sub.S2489s3
