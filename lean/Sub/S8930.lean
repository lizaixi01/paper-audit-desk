import Mathlib
import Audit.A7341

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8930

/-- Claim 1 is refuted at p=5, l=4: a length-5 word cannot have pair weight 6. -/
theorem refute_claim_1 : ¬ Audit.A7341.claim_1 := by
  letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  letI : NeZero 5 := ⟨by norm_num⟩
  letI : NeZero (4 * 5) := ⟨by norm_num⟩
  letI : NeZero (Nat.lcm 2 4 * 5) := ⟨by norm_num⟩
  have hω : IsPrimitiveRoot (2 : ZMod 5) 4 := by
    rw [IsPrimitiveRoot.iff_orderOf]
    rw [orderOf_eq_iff (by norm_num : 0 < 4)]
    constructor
    · decide
    · intro m hm hmpos
      interval_cases m <;> decide
  intro hclaim
  have hmds := hclaim 5 (by norm_num) 4 (by norm_num) (2 : ZMod 5) hω
  obtain ⟨c, hc, hcnz, hw⟩ := hmds.1.1.2
  have hbound : Audit.A7341.spWeight c ≤ 5 := by
    unfold Audit.A7341.spWeight
    calc
      (Finset.univ.filter (fun i : Fin 5 => (c i, Audit.A7341.spShift c i) ≠ (0, 0))).card ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 5 := by simp
  omega

end Sub.S8930
