import Mathlib
import Audit.A3064
import Audit.A3064s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3064s5

open Audit.A3064 Audit.A3064s5

private theorem same_B (n k : ℕ) : B_nk n k = (Bnk n k : ℂ) := by
  rw [B_nk,y1_eq_sum,←mul_assoc,mul_inv_cancel₀ (show (k.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero k),one_mul,Bnk]
  push_cast
  simp

private theorem compare_sum (d k : ℕ) (m : ℕ → ℚ) :
    (∑ v : Fin d, (m v.val : ℂ) * B_nk (d-v.val) k =
     (2 : ℂ) ^ ((k : ℤ) - (d : ℤ)) * (Nat.choose k d : ℂ)) ↔
    ∑ v ∈ Finset.range d, m v * Bnk (d - v) k =
      (2 : ℚ) ^ ((k : ℤ) - (d : ℤ)) * (k.choose d : ℚ) := by
  rw [← Rat.cast_inj (α:=ℂ)]
  simp_rw [same_B]
  push_cast
  rw [Fin.sum_univ_eq_sum_range
    (fun v : ℕ => (m v : ℂ) * (Bnk (d-v) k : ℂ)) d]

theorem solution : Audit.A3064.claim_5 ↔ Audit.A3064s5.claim_1 := by
  constructor
  · intro h d k m hd _ hm
    apply (compare_sum d k m).mp
    exact h d k (fun i => m i.val) hd hm
  · intro h d k m hd hm
    let extend (i : ℕ) := if hi : i < d+1 then m ⟨i,hi⟩ else 0
    have h0 : extend 0 ≠ 0 := by simpa [extend] using hm
    have ans := (compare_sum d k extend).mpr
      (h d k extend hd (fun _ _ => Set.mem_univ _) h0)
    have hx (v : Fin d) : extend v.val = m v.castSucc := by
      rw [show extend v.val = m ⟨v.val,Nat.lt_succ_of_lt v.isLt⟩ from dif_pos _]
      rfl
    simpa only [hx] using ans

end Sub.S3064s5
