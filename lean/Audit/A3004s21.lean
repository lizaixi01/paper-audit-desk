import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s21

def paperBar {R : Type*} [Ring R] (t : R) : R := 1 - t

def claim_1 : Prop :=
  ∀ x t : Rat,
    ((1 - paperBar (x⁻¹) * t) * (1 - x⁻¹ * paperBar t) *
        (1 - paperBar (x⁻¹) * paperBar t)) / (t + x⁻¹ - 1) *
      ((1 - paperBar x * t) * (1 - x * paperBar t) *
        (1 - paperBar x * paperBar t)) / (t + x - 1) =
    (((1 - paperBar x * paperBar t) * (1 - paperBar x * t)) / x) ^ 2

end Audit.A3004s21
