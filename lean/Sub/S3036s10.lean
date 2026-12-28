import Mathlib
import Audit.A3036
import Audit.A3036s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3036s10

theorem solution : Audit.A3036.claim_10 ↔ Audit.A3036s10.claim_1 := by
  constructor
  · intro h n hn a b
    refine ⟨fun i => rfl, _, rfl, ?_⟩
    unfold Audit.A3036s10.Nseq
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact h a b n
  · intro h a b n
    by_cases hz : n = 0
    · simp [hz]
    have hn : 0 < n := Nat.pos_of_ne_zero hz
    obtain ⟨w,hw,he⟩ := (h n hn 0 1).2
    rw [hw] at he
    simp only [Audit.A3036s10.Nseq, Nat.cast_zero, Nat.cast_one, zero_add, mul_one] at he
    have hcoeff : (∑ i ∈ Finset.range n, ((3 : ℝ)^i-1)/2) =
        ((3 : ℝ)^n - 1)/4 + (n : ℝ)*(0 - 1/2) := by
      have hc := congrArg (fun x : ℚ => (x : ℝ)) he
      push_cast at hc
      exact hc
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcoeff, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    ring

end Sub.S3036s10
