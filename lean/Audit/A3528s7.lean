import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s7

structure DRG (N : ℕ) where
  delta : ℤ
  twoFoldDistanceRegularCover : Prop
  pstAt : ℝ → Prop

def claim_1 : Prop :=
  (∀ N : ℕ, ∀ X : DRG N,
    X.twoFoldDistanceRegularCover → X.delta = -2 →
      X.pstAt (Real.pi / Real.sqrt (N : ℝ))) ∧
  (∀ N : ℕ, ∀ X : DRG N,
    X.twoFoldDistanceRegularCover → X.delta = 2 →
      ((∃ t : ℝ, X.pstAt t) ↔ 8 ∣ N) ∧
      ((∃ t : ℝ, X.pstAt t) → X.pstAt (Real.pi / 2)))

end Audit.A3528s7
