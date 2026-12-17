import Mathlib
import Audit.A4832
import Audit.A4832s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4832s12

set_option maxHeartbeats 100000 in
private theorem finite_mass (G : Type) [Group G] [Fintype G] :
    Audit.A4832.mass G = Audit.A4832s12.m G := by
  unfold Audit.A4832.mass Audit.A4832s12.m
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl (fun x _ => (one_div (orderOf x : ℝ)).symm)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4832.claim_12 ↔ Audit.A4832s12.claim_1 := by
  unfold Audit.A4832.claim_12 Audit.A4832s12.claim_1 Audit.A4832.extremeFactors
    Audit.A4832.greatestFactor
  constructor
  · intro h n _ p hn hp hd hm
    have result := h n n.minFac p
      ⟨hn, ⟨hp,hd,hm⟩, Nat.minFac_prime (ne_of_gt hn), Nat.minFac_dvd n,
        fun r hr hrd => Nat.minFac_le_of_dvd hr.two_le hrd⟩
    rw [finite_mass] at result
    exact result
  · rintro h n q p ⟨hn,⟨hp,hd,hm⟩,_,_,_⟩
    letI : NeZero n := ⟨(Nat.zero_lt_one.trans hn).ne'⟩
    rw [finite_mass]
    exact h n p hn hp hd hm

end Sub.S4832s12
