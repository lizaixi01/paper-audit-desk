import Mathlib
import Audit.A10236
import Audit.A10236s42

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s42

open Audit.A10236 Audit.A10236s42

private theorem sameObjective (n d : ℕ) (Y : Fin n → ℝ)
    (X : Fin n → Fin d → ℝ) (P : Fin d → ℝ → ℝ)
    (b a : Fin d → ℝ) :
    llaObjective n d Y X P b a =
    weighted (Matrix.of X) Y (llaWeight d P b) a := by
  unfold llaObjective weighted fitLoss
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, div_eq_mul_inv, one_mul]
  rw [mul_comm]

private theorem linWeight (d : ℕ) (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) :
    llaWeight d (fun j x => w j * x) 0 = w := by
  funext j
  have hd (x : ℝ) : deriv (fun z : ℝ => w j * z) x = w j := by
    simp
  rw [llaWeight, hd, abs_of_nonneg (hw j)]

theorem solution : Audit.A10236.claim_42 ↔ Audit.A10236s42.claim_1 := by
  constructor
  · intro h n d hn y X P b β γ t ht hu
    simp only [sameObjective]
    exact h n d hn (Matrix.of X) y (llaWeight d P b) β γ
      (fun j => abs_nonneg _) t (1-t) ht (sub_nonneg.mpr hu) (by ring)
  · intro h n d hn X y w a b hw r s hr hs he
    have e := h n d hn y (fun i j => X i j) (fun j z => w j * z) 0
      a b r hr (by linarith)
    have es : 1 - r = s := by linarith
    simp only [sameObjective, linWeight d w hw, es] at e
    exact e

end Sub.S10236s42
