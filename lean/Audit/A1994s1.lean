import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1994s1

def onShortWeierstrassCurve (A B x y : ℚ) : Prop :=
  y ^ 2 = x ^ 3 + A * x + B

def groupDoubleSlope (A x y : ℚ) : ℚ :=
  (3 * x ^ 2 + A) / (2 * y)

def groupDoublePoint (A x y : ℚ) : ℚ × ℚ :=
  let slope : ℚ := groupDoubleSlope A x y
  let nu : ℚ := y - slope * x
  let x3 : ℚ := slope ^ 2 - x - x
  let y3 : ℚ := -(slope * x3 + nu)
  (x3, y3)

def bachetDoublePoint (c : ℤ) (x y : ℚ) : ℚ × ℚ :=
  ((x ^ 4 - 8 * c * x) / (4 * y ^ 2),
   (-x ^ 6 - 20 * c * x ^ 3 + 8 * c ^ 2) / (8 * y ^ 3))

def claim_1 : Prop :=
  ∀ (c : ℤ) (x y : ℚ),
    y ^ 2 - x ^ 3 = c →
    y ≠ 0 →
    onShortWeierstrassCurve 0 c x y ∧
    groupDoublePoint 0 x y = bachetDoublePoint c x y ∧
    onShortWeierstrassCurve 0 c
      (bachetDoublePoint c x y).1
      (bachetDoublePoint c x y).2

end Audit.A1994s1
