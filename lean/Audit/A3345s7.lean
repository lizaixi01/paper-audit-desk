import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3345s7

def paper_z : PowerSeries ℤ :=
  PowerSeries.mk (fun n : ℕ => if n = 1 then (1 : ℤ) else 0)

def one_plus_z_inv : PowerSeries ℤ :=
  PowerSeries.mk (fun n : ℕ => (-1 : ℤ) ^ n)

def claim_1 : Prop :=
  paper_z * one_plus_z_inv * one_plus_z_inv =
    PowerSeries.mk (fun r : ℕ =>
      if r = 0 then (0 : ℤ) else (-1 : ℤ) ^ (r + 1) * (r : ℤ))

end Audit.A3345s7
