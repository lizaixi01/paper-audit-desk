import Mathlib
import Audit.A3006
import Audit.A3006s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3006s6

open Audit.A3006
open Audit.A3006s6

theorem leftover (n k : ℕ) (hk : 2 ≤ k) (hn : k ≤ n) :
    (n - 2) % (2 * k - 1) + 2 = k ∨ (n - 2) % (2 * k - 1) + 2 = k + 1 ↔
    ∃ s r : ℕ, 1 ≤ s ∧ 2 ≤ r ∧ r ≤ 2 * k ∧
      n = (s - 1) * (2 * k - 1) + r ∧ (r = k ∨ r = k + 1) := by
  constructor
  · intro h
    refine ⟨(n-2)/(2*k-1) + 1, (n-2)%(2*k-1)+2, Nat.succ_pos _, by omega, by omega, ?_, h⟩
    have e := Nat.mod_add_div (n-2) (2*k-1)
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_comm ((n-2)/(2*k-1))]
    omega
  · rintro ⟨s,r,hs,hr,hb,eq,hm⟩
    have er : n - 2 = (r-2) + (s-1)*(2*k-1) := by omega
    rw [er, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show r - 2 < 2*k-1 by omega)]
    omega

theorem onlyIfRem (n k : ℕ) (hk : 2 ≤ k) (hn : k ≤ n)
    (he : hOne n k = gCactus n k) :
    (n-2)%(2*k-1)+2 = k ∨ (n-2)%(2*k-1)+2 = k+1 := by
  let q := (n-2)/(2*k-1)
  let r := (n-2)%(2*k-1) + 2
  have en : n = (2*k-1)*q + r := by
    have e := Nat.mod_add_div (n-2) (2*k-1)
    unfold q r
    omega
  change k.choose 2 + k*(n-k) = q*(2*k).choose 2 + r.choose 2 at he
  have eq := congrArg (fun t : ℕ => (t : ℚ)) he
  have eQ := congrArg (fun t : ℕ => (t : ℚ)) en
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_choose_two, Nat.cast_ofNat] at eq
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ 2*k by omega), Nat.cast_one, Nat.cast_ofNat] at eQ
  have z : ((r : ℚ) - k) * ((r : ℚ) - (k + 1)) = 0 := by
    rw [eQ] at eq
    linarith only [eq]
  change r = k ∨ r = k + 1
  rcases mul_eq_zero.mp z with ha | hb
  · left
    exact_mod_cast sub_eq_zero.mp ha
  · right
    exact_mod_cast sub_eq_zero.mp hb

theorem solution : Audit.A3006.claim_6 ↔ Audit.A3006s6.claim_1 := by
  constructor
  · intro h n k hk hn
    obtain ⟨le, iff⟩ := h k n (by omega) hn
    exact ⟨le, fun wit => iff.mpr ((leftover n k (by omega) hn).mpr wit)⟩
  · intro h k n hk hn
    obtain ⟨le, cond⟩ := h n k (by omega) hn
    exact ⟨le, onlyIfRem n k hk hn, fun hm => cond ((leftover n k hk hn).mp hm)⟩

end Sub.S3006s6
