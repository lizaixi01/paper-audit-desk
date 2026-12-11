import Mathlib
import Audit.A1681

set_option autoImplicit false

namespace Sub.S2107

theorem solution : Audit.A1681.claim_14 := by
  intro n _hn M hsym hsq i
  have hswap : ∀ a b : Fin n, M b a = M a b := by
    intro a b
    have h := congrArg (fun X : Matrix (Fin n) (Fin n) ℤ => X a b) hsym
    simpa [Matrix.transpose_apply] using h
  have hdi := hsq i i
  simp only [pow_two, Matrix.mul_apply] at hdi
  have hgoal : (∑ j : Fin n, M i j) % 2 = 0 := by
    calc (∑ j : Fin n, M i j) % 2
        = (∑ j : Fin n, (M i j) % 2) % 2 := Finset.sum_int_mod _ _ _
      _ = (∑ k : Fin n, (M i k * M k i) % 2) % 2 := by
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          rw [hswap i k, ← pow_two, Int.sq_emod_two]
      _ = (∑ k : Fin n, M i k * M k i) % 2 := (Finset.sum_int_mod _ _ _).symm
      _ = 0 := hdi
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [mul_one]
  exact hgoal

end Sub.S2107
