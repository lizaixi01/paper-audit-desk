import Mathlib
import Audit.A4068
import Audit.A4068s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6320

lemma meetsFam_iff_isIntersecting (F : Finset (Finset ℕ)) :
    Audit.A4068.meetsFam F ↔ Audit.A4068s9.isIntersecting F := by
  unfold Audit.A4068.meetsFam Audit.A4068s9.isIntersecting
  constructor
  · intro h A hA B hB
    exact Finset.not_disjoint_iff_nonempty_inter.mp (h hA hB)
  · intro h A hA B hB
    exact Finset.not_disjoint_iff_nonempty_inter.mpr (h A hA B hB)

lemma rcX_eq_realChoose (x : ℝ) (m : ℕ) :
    Audit.A4068.rcX x m = Audit.A4068s9.realChoose x m := by
  induction m with
  | zero =>
    simp [Audit.A4068.rcX, Audit.A4068s9.realChoose]
  | succ m ih =>
    have hstep : Audit.A4068.rcX x (m + 1) * ((m + 1 : ℕ) : ℝ) =
        Audit.A4068.rcX x m * (x - (m : ℝ)) := by
      have h := Ring.choose_smul_choose x (Nat.le_succ m)
      rw [Nat.choose_succ_self_right, Nat.succ_eq_add_one, Nat.add_sub_cancel_left,
        Ring.choose_one_right, nsmul_eq_mul, mul_comm] at h
      exact h
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    apply mul_right_cancel₀ hne
    rw [hstep, ih]
    unfold Audit.A4068s9.realChoose
    rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
    field_simp

theorem solution : Audit.A4068.claim_9 ↔ Audit.A4068s9.claim_1 := by
  constructor
  · intro h n k hk hn F hF hi u hu huk hd
    have hi' : Audit.A4068.meetsFam F := (meetsFam_iff_isIntersecting F).mpr hi
    have hd' : Audit.A4068.rcX ((n : ℝ) - u - 1) (n - k - 1) ≤ (Audit.A4068.diversityX n F : ℝ) := by
      rwa [rcX_eq_realChoose]
    have hres := h n k hk hn F hF hi' u hu huk hd'
    rwa [rcX_eq_realChoose, rcX_eq_realChoose] at hres
  · intro h n k hk hn F hF hi u hu huk hd
    have hi' : Audit.A4068s9.isIntersecting F := (meetsFam_iff_isIntersecting F).mp hi
    have hd' : Audit.A4068s9.realChoose ((n : ℝ) - u - 1) (n - k - 1) ≤
        (Audit.A4068s9.diversity n F : ℝ) := by
      rwa [← rcX_eq_realChoose]
    have hres := h n k hk hn F hF hi' u hu huk hd'
    rwa [rcX_eq_realChoose, rcX_eq_realChoose]

end Sub.S6320
