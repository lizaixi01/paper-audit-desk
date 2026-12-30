import Audit.A10905
import Audit.A10905s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11223

theorem solution : Audit.A10905.claim_9 ↔ Audit.A10905s9.claim_1 := by
  have constraint_eq (d : ℕ) :
      @Audit.A10905.sphereConstraint d =
        (fun x : EuclideanSpace ℝ (Fin d) => (∑ i : Fin d, x i ^ 2) - 1) := by
    funext x
    unfold Audit.A10905.sphereConstraint
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [Real.inner_apply, pow_two]
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    intro d _
    have bounds := h d
    rw [constraint_eq d] at bounds
    exact bounds
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    intro d x hx
    have hd : 0 < d := by
      by_contra hn
      have hz : d = 0 := Nat.eq_zero_of_not_pos hn
      subst d
      have hx0 : x = 0 := Subsingleton.elim _ _
      simp [hx0] at hx
    rw [constraint_eq d]
    exact h d hd x hx

end Sub.S11223
