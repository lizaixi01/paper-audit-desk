import Mathlib
import Audit.A4832
import Audit.A4832s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4832s19

set_option maxHeartbeats 100000 in
private theorem finite_mass (G : Type) [Group G] [Fintype G] :
    Audit.A4832.mass G = Audit.A4832s19.mass G := by
  unfold Audit.A4832.mass Audit.A4832s19.mass
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl (fun x _ => (one_div (orderOf x : ℝ)).symm)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4832.claim_19 ↔ Audit.A4832s19.claim_1 := by
  unfold Audit.A4832.claim_19 Audit.A4832s19.claim_1
  constructor
  · intro h q _ hp t l ht hl
    have result := h q t l hp ht hl
    rw [finite_mass (Audit.A4832.Cn (q ^ 2)), finite_mass (Audit.A4832.Cn q × Audit.A4832.Cn q)]
      at result
    exact result
  · intro h q t l hp ht hl
    letI : NeZero q := ⟨hp.ne_zero⟩
    rw [finite_mass (Audit.A4832.Cn (q ^ 2)), finite_mass (Audit.A4832.Cn q × Audit.A4832.Cn q)]
    exact h q hp t l ht hl

end Sub.S4832s19
