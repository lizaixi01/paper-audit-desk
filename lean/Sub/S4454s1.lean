import Mathlib
import Audit.A4454
import Audit.A4454s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4454s1

private lemma intLogistic_eq_F (μ : ℕ) :
    Audit.A4454.intLogistic μ = Audit.A4454s1.F (μ : ℤ) := rfl

private lemma valuationCondition_iff (μ : ℕ) (x : ℤ) (i t : ℕ) :
    Audit.A4454.valuationCondition μ x i t ↔
      (3 : ℤ) ^ t ∣ ((Audit.A4454s1.F (μ : ℤ))^[i] x) - x := by
  unfold Audit.A4454.valuationCondition
  rw [intLogistic_eq_F]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]
  push_cast
  rfl

theorem solution : Audit.A4454.claim_1 ↔ Audit.A4454s1.claim_1 := by
  unfold Audit.A4454.claim_1 Audit.A4454s1.claim_1
  constructor
  · intro h n μ x w t hn hxn hw ht hμ h1 h2
    have hx3 : x % 3 = 0 := by
      have h31 : (3 : ℤ) ∣ (3 : ℤ) ^ n := dvd_pow_self 3 (Nat.ne_of_gt hn)
      exact Int.emod_eq_zero_of_dvd (dvd_trans h31 hxn)
    have hres := h μ x w t hw ht hμ hx3
      ((valuationCondition_iff μ x (μ % 3) w).mpr h1)
      (fun hv => h2 ((valuationCondition_iff μ x (μ % 3) (w + 1)).mp hv))
    exact ⟨(valuationCondition_iff μ x ((μ % 3) * 3 ^ t) (w + t)).mp hres.1,
      fun hd => hres.2 ((valuationCondition_iff μ x ((μ % 3) * 3 ^ t) (w + t + 1)).mpr hd)⟩
  · intro h μ x w t hw ht hμ hx3 h1 h2
    have hx1 : (3 : ℤ) ^ 1 ∣ x := by
      rw [pow_one]
      exact Int.dvd_of_emod_eq_zero hx3
    have hres := h 1 μ x w t Nat.one_pos hx1 hw ht hμ
      ((valuationCondition_iff μ x (μ % 3) w).mp h1)
      (fun hd => h2 ((valuationCondition_iff μ x (μ % 3) (w + 1)).mpr hd))
    exact ⟨(valuationCondition_iff μ x ((μ % 3) * 3 ^ t) (w + t)).mpr hres.1,
      fun hv => hres.2 ((valuationCondition_iff μ x ((μ % 3) * 3 ^ t) (w + t + 1)).mp hv)⟩

end Sub.S4454s1
