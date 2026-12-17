import Mathlib
import Audit.A3490
import Audit.A3490s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3490s1

set_option maxHeartbeats 100000 in
private theorem repeated_coordinate {N : ℕ} (a c : Fin N → ZMod 3)
    (h : a + a + c = 0) : a = c := by
  funext i
  have hcoord : a i + a i + c i = 0 := congrFun h i
  have htriple : a i + a i + a i = 0 := by
    rw [← two_nsmul, ← succ_nsmul, ← Nat.cast_smul_eq_nsmul (R := ZMod 3), ZMod.natCast_self,
      zero_smul]
  exact add_left_cancel (htriple.trans hcoord.symm)

set_option maxHeartbeats 100000 in
private theorem same_cap {N : ℕ} (A : Finset (Fin N → ZMod 3)) :
    Audit.A3490.IsCapSet A ↔ Audit.A3490s1.capSet A := by
  unfold Audit.A3490.IsCapSet Audit.A3490s1.capSet
  constructor
  · intro h a ha b hb c hc hz
    have hab : a = b := by
      by_contra hne
      have hbc : b ≠ c := by
        intro he
        subst c
        have hsum : b + b + a = 0 := by
          rw [add_comm (b + b) a, ← add_assoc]
          exact hz
        exact hne (repeated_coordinate b a hsum).symm
      have hac : a ≠ c := by
        intro he
        subst c
        have hsum : a + a + b = 0 := by
          rw [add_right_comm]
          exact hz
        exact hne (repeated_coordinate a b hsum)
      exact (h a ha b hb c hc hne hbc hac) hz
    subst b
    exact ⟨rfl, repeated_coordinate a c hz⟩
  · intro h a ha b hb c hc hab _ _ hz
    exact hab (h a ha b hb c hc hz).1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3490.claim_1 ↔ Audit.A3490s1.claim_1 := by
  unfold Audit.A3490.claim_1 Audit.A3490s1.claim_1
  constructor
  · rintro ⟨e, C, he, h⟩
    refine ⟨e, he, max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
    intro n hn A hcap
    have horig := h n (Nat.succ_le_of_lt hn) A ((same_cap A).mpr hcap)
    exact horig.trans (div_le_div_of_nonneg_right (le_max_left C 1)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  · rintro ⟨e, he, C, _, h⟩
    exact ⟨e, C, he, fun n hn A hcap => h n hn A ((same_cap A).mp hcap)⟩

end Sub.S3490s1
