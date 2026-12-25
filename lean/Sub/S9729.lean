import Audit.A4236
import Audit.A4236s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9729

theorem solution : Audit.A4236.claim_1 ↔ Audit.A4236s1.claim_1 := by
  constructor
  · intro h input a b c hab hbc hdiff ha hb
    exact h input a b c hab hbc hdiff.continuous.continuousOn
      hdiff.differentiableOn ha hb
  · intro h f a b c hab hbc hc hd h1 h2
    have hzero : ∃ u v : ℝ, a < u ∧ u < b ∧ b < v ∧ v < c ∧
        deriv (fun _ : ℝ => (0 : ℝ)) u = 0 ∧
        deriv (fun _ : ℝ => (0 : ℝ)) v = 0 :=
      h (fun _ : ℝ => (0 : ℝ)) a b c hab hbc (differentiable_const 0) rfl rfl
    obtain ⟨u, hu, du⟩ := exists_deriv_eq_zero hab
      (hc.mono (Set.Icc_subset_Icc_right hbc.le)) h1
    obtain ⟨v, hv, dv⟩ := exists_deriv_eq_zero hbc
      (hc.mono (Set.Icc_subset_Icc_left hab.le)) h2
    rcases hzero with ⟨u₀, v₀, h₀⟩
    exact ⟨u, v, hu.1, hu.2, hv.1, hv.2, du, dv⟩

end Sub.S9729
