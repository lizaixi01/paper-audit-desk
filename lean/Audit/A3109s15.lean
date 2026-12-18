import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3109s15

open scoped ComplexOrder NNReal

noncomputable def geometricMean {D : Type} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (A B : D) (v : ℝ) : D :=
  let C := A ^ (-(1/2) : ℝ)
  let S := A ^ (1/2 : ℝ)
  S * ((C * B * C)^v) * S

noncomputable def expR (r x : ℝ) : ℝ := (1+r*x)^(1/r)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (D : Type) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (A B : D) (m m' M' M v : ℝ),
    IsStrictlyPositive A → IsStrictlyPositive B →
    0 < m → m' < M' → 0 ≤ v → v ≤ 1 →
    ((m • (1 : D) ≤ A ∧ A ≤ m' • (1 : D) ∧ M' • (1 : D) ≤ B ∧ B ≤ M • (1 : D)) ∨
     (m • (1 : D) ≤ B ∧ B ≤ m' • (1 : D) ∧ M' • (1 : D) ≤ A ∧ A ≤ M • (1 : D))) →
    ∀ r₁ r₂ : ℝ, -1 ≤ r₁ → r₁ < 0 → 0 < r₂ → r₂ ≤ 1 →
    let h := M/m
    let h' := M'/m'
    let L := expR r₁ (v*(1-v)/2*((h-1)/h)^2)
    let U := expR r₂ (v*(1-v)/2*(h'-1)^2)
    let Q := geometricMean A B v
    L • Q ≤ (1-v) • A + v • B ∧ (1-v) • A + v • B ≤ U • Q

end Audit.A3109s15
