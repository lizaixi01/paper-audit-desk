import Audit.A8664
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9380

theorem solution : Audit.A8664.claim_6 := by
  intro r k hr hk
  have hp : 0 < r + 1 := by omega
  have h (q t : ℕ) (ht : 0 < t) (hlt : t < r + 1) :
      (r * ((r+1)*q + t) + r) / (r + 1) +
      ((r+1)*q + t + r) / (r + 1) = (r+1)*q + t + 1 := by
    have e : r * ((r+1)*q + t) + r = (r+1)*(r*q+t) + (r-t) := by
      calc
        _ = r * ((r+1)*q + t) + (t + (r-t)) := by rw [Nat.add_sub_of_le (by omega : t ≤ r)]
        _ = _ := by ring
    have f : (r+1)*q + t + r = (r+1)*(q+1) + (t-1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [e, f, Nat.mul_add_div hp, Nat.mul_add_div hp,
      Nat.div_eq_of_lt (by omega : r-t < r+1), Nat.div_eq_of_lt (by omega : t-1 < r+1)]
    ring
  have hn : k % (r+1) ≠ 0 := fun he => hk (Nat.dvd_of_mod_eq_zero he)
  have ans := h (k / (r+1)) (k % (r+1)) (by omega) (Nat.mod_lt _ hp)
  rwa [Nat.div_add_mod] at ans

end Sub.S9380
