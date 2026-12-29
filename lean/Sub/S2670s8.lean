import Mathlib
import Audit.A2670
import Audit.A2670s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2670s8

open Audit.A2670 Audit.A2670s8

variable {a b c : ℕ}

private theorem sq (X : Tensor3 a b c) : frobNorm3 X ^ 2 = hsiFroSq X := by
  have p : inner3 X X = hsiFroSq X := by simp only [inner3, hsiFroSq, pow_two]
  rw [frobNorm3,p,Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem sameUpdate (Y X G : Tensor3 a b c) (r m : ℝ) :
    applyTensor3 (softThreshPrinted (r / m)) (Y - X + (1/m) • G) =
      sUpdate r m Y X G := by
  funext i j k
  simp only [applyTensor3, sUpdate, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, div_eq_mul_inv, one_mul, show m⁻¹ * G i j k = G i j k * m⁻¹ from mul_comm _ _]
  rfl

theorem solution : Audit.A2670.claim_8 ↔ Audit.A2670s8.claim_1 := by
  unfold Audit.A2670.claim_8
  simp only [sq,sameUpdate]
  constructor
  · intro h i j k r m Y X G hr hm S
    by_cases pos : 0 < i ∧ 0 < j ∧ 0 < k
    · exact h i j k pos.1 pos.2.1 pos.2.2 r m hr hm Y X G S
    · have u : sUpdate r m Y X G = S := by
        funext x y z
        exact False.elim (pos ⟨Nat.zero_lt_of_lt x.isLt,Nat.zero_lt_of_lt y.isLt,Nat.zero_lt_of_lt z.isLt⟩)
      rw [u]
  · intro h i j k _ _ _ r m hr hm Y X G S
    exact h i j k r m Y X G hr hm S

end Sub.S2670s8
