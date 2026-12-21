import Audit.A1969

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9161

theorem prove_claim_1 : Audit.A1969.claim_1 := by
  unfold Audit.A1969.claim_1 Audit.A1969.weight
  intro n d k δ f₁ p f h₁ h₂
  have hs : (∑ i, ((d-1)*p i-d-1) * f i) = (d-1) * (∑ i, p i*f i) - (d+1) * (∑ i, f i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  linear_combination (d-1)/2 * h₁ - (d+1)/2 * h₂

theorem prove_claim_3 : Audit.A1969.claim_3 := by
  intro d n g δ hg hδ
  rw [hδ]
  exact div_nonneg (Finset.sum_nonneg (fun i _ => hg i)) (Nat.cast_nonneg _)

end Sub.S9161
