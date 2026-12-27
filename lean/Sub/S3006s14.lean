import Mathlib
import Audit.A3006
import Audit.A3006s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3006s14

open Audit.A3006
open Audit.A3006s14

theorem halfProduct (n : ℕ) : n ^ 2 = 4 * turanTwoEdgeCount n ∨
    n ^ 2 = 4 * turanTwoEdgeCount n + 1 := by
  unfold turanTwoEdgeCount
  by_cases he : n % 2 = 0
  · left
    have e : n = 2 * (n / 2) := by omega
    have h : n - n / 2 = n / 2 := by omega
    rw [h]
    calc
      _ = (2 * (n / 2)) ^ 2 := congrArg (fun x : ℕ => x ^ 2) e
      _ = _ := by ring
  · right
    have e : n = 2 * (n / 2) + 1 := by omega
    have h : n - n / 2 = n / 2 + 1 := by omega
    rw [h]
    calc
      _ = (2 * (n / 2) + 1) ^ 2 := congrArg (fun x : ℕ => x ^ 2) e
      _ = _ := by ring

theorem countFl (n : ℕ) : turanTwoEdgeCount n = fl4 n := by
  unfold fl4
  rw [← pow_two]
  have base := halfProduct n
  omega

theorem floorFl (n : ℕ) : quarterSquareNatFloor n = fl4 n := by
  simp only [quarterSquareNatFloor, pow_two, fl4]

theorem roundGap (n : ℕ) : (fl4 n : ℚ) ≤ quarterSquareRat n ∧
    quarterSquareRat n ≤ (fl4 n : ℚ) + 1/4 := by
  have base := halfProduct n
  rw [countFl] at base
  have low : 4 * fl4 n ≤ n ^ 2 := by omega
  have high : n ^ 2 ≤ 4 * fl4 n + 1 := by omega
  have a : 4 * (fl4 n : ℚ) ≤ (n : ℚ) ^ 2 := by exact_mod_cast low
  have b : (n : ℚ) ^ 2 ≤ 4 * (fl4 n : ℚ) + 1 := by exact_mod_cast high
  unfold quarterSquareRat
  constructor <;> linarith

theorem solution : Audit.A3006.claim_14 ↔ Audit.A3006s14.claim_1 := by
  constructor
  · intro h k a b hk ha hb
    have e : fl4 a + fl4 b + 1 ≤ fl4 (a+b-1) := h a b (by omega) hb
    have u : (fl4 a : ℚ) + (fl4 b : ℚ) + 1 ≤ (fl4 (a+b-1) : ℚ) := by exact_mod_cast e
    obtain ⟨la,ua⟩ := roundGap a
    obtain ⟨lb,ub⟩ := roundGap b
    simp only [countFl, floorFl, Nat.cast_add]
    exact ⟨add_le_add la lb, by linarith, True.intro⟩
  · intro h a b ha hb
    obtain ⟨lo,hi,_⟩ := h 2 a b (by norm_num) ha hb
    have e := lo.trans_lt hi
    rw [countFl, countFl, floorFl] at e
    exact_mod_cast e

end Sub.S3006s14
