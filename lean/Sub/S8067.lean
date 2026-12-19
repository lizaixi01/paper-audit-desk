import Mathlib
import Audit.A2393

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8067

open Audit.A2393 Finset

-- Cap the integer part by n-1 so that the all-ones vector also has
-- a representative in the displayed net.
theorem prove_claim_3 : Audit.A2393.claim_3 := by
  intro n x hn box
  let s := ∑ i, x i
  have lo : 0 ≤ s := sum_nonneg fun i _ => (box i).1
  have hi : s ≤ n := by
    simpa using sum_le_sum (s:=univ) (fun i _ => (box i).2)
  let k := min ⌊s⌋₊ (n-1)
  have lower : (k:ℝ) ≤ s :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le lo)
  have upper : s ≤ (k:ℝ)+1 := by
    unfold k
    rcases le_total ⌊s⌋₊ (n-1) with h|h
    · rw [min_eq_left h];exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_right h,Nat.cast_sub hn,Nat.cast_one];linarith
  refine ⟨k,lt_of_le_of_lt (min_le_right _ _) (by omega),?_⟩
  have one (i) : (s-x i-(k:ℝ))^2 ≤ 1 := by
    have a : -1 ≤ s-x i-(k:ℝ) := by linarith [(box i).2]
    have b : s-x i-(k:ℝ) ≤ 1 := by linarith [(box i).1]
    nlinarith
  apply le_trans (sum_le_sum (s:=univ) (fun i _ => one i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  linarith [show 0 ≤ (n:ℝ) by positivity]

end Sub.S8067
