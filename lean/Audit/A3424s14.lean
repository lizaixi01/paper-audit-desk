import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s14

structure PrimitiveBCHCode where
  fieldCard : ℕ
  dimension : ℕ
  minimumNonzeroWeight : ℕ
  maximumNonzeroWeight : ℕ
  designDistance : ℕ

def delta₂ (q m : ℕ) : ℕ :=
  (q - 1) * q ^ (m - 1) - 1 - q ^ ((m - 1) / 2)

def delta₃ (q m : ℕ) : ℕ :=
  (q - 1) * q ^ (m - 1) - 1 - q ^ ((m + 1) / 2)

def weightRatio (C : PrimitiveBCHCode) : ℚ :=
  (C.minimumNonzeroWeight : ℚ) / (C.maximumNonzeroWeight : ℚ)

def claim_1 : Prop :=
  ∀ (p e q m n : ℕ),
    Prime p ∧
    0 < e ∧
    q = p ^ e ∧
    1 < m ∧
    5 ≤ m ∧
    n = q ^ m - 1 →
    ∀ (C₂ C₃ : PrimitiveBCHCode),
      C₂.fieldCard = q ∧
      C₃.fieldCard = q ∧
      C₂.designDistance = delta₂ q m ∧
      C₃.designDistance = delta₃ q m ∧
      0 < C₂.maximumNonzeroWeight ∧
      0 < C₃.maximumNonzeroWeight →
      weightRatio C₂ > (q - 1 : ℚ) / q ∧
      weightRatio C₃ > (q - 1 : ℚ) / q

end Audit.A3424s14
