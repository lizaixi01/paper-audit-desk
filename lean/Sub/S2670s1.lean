import Mathlib
import Audit.A2670
import Audit.A2670s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2670s1

open Audit.A2670
open Audit.A2670s1 hiding Tensor3

variable {a b c d m n : ℕ}

private theorem size (U : Matrix (Fin a) (Fin d) ℝ) (h : U.transpose * U = 1) : d ≤ a := by
  have p := (Matrix.rank_mul_le_right U.transpose U).trans U.rank_le_card_height
  simpa only [h, Matrix.rank_one, Fintype.card_fin] using p

private theorem frob (X : Tensor3 a b c) : frobNorm3 X ^ 2 = frobSq X := by
  have p : inner3 X X = frobSq X := by simp only [inner3, frobSq, pow_two]
  rw [frobNorm3,p,Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem unpack (C : Tensor3 d m n)
    (U : Matrix (Fin a) (Fin d) ℝ) (V : Matrix (Fin b) (Fin m) ℝ)
    (W : Matrix (Fin c) (Fin n) ℝ) :
    tuckerProd C U V W = tucker3 C U V W := by
  funext i j k
  simp only [tuckerProd, mode3Prod, mode2Prod, mode1Prod, tucker3, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, q]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem solution : Audit.A2670.claim_1 ↔ Audit.A2670s1.claim_1 := by
  unfold Audit.A2670.claim_1
  simp only [frob,unpack]
  constructor
  · intro h i j k r s t Y S N Z G H μ hm X C U V W hu hv hw eq
    subst X
    have p := h i j k r s t (size U hu) (size V hv) (size W hw)
      μ hm Y S N Z G H C U V W hu hv hw
    constructor
    · intro q
      apply p.mp
      intro D A B F f g l
      exact q _ D A B F f g l rfl
    · intro q X D A B F f g l x
      subst X
      exact p.mpr q D A B F f g l
  · intro h i j k r s t _ _ _ μ hm Y S N Z G H C U V W hu hv hw
    have p := h i j k r s t Y S N Z G H μ hm _ C U V W hu hv hw rfl
    constructor
    · intro q
      apply p.mp
      intro X D A B F f g l x
      subst X
      exact q D A B F f g l
    · intro q D A B F f g l
      exact p.mpr q _ D A B F f g l rfl

end Sub.S2670s1
