import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s99

def rho6 (s t : ℕ → ℤ) : ℤ :=
  8 * s 14 + 14 * s 13 + 11 * t 10 + 7 * s 12 + 4 * s 11 +
    6 * t 8 + 7 * s 10 + 8 * s 9 + 89 * t 4 + 14 * t 3 +
    32 * s 3 + 121 * t 1 - 10 * s 18 - 4 * t 12 - 15 * t 9 -
    15 * t 6 - 12 * s 8 - 28 * t 5 - 12 * s 7 - 21 * s 6 -
    81 * s 2 - 73 * s 1 - 51

def claim_1 : Prop :=
  ∀ (rho sigma tsigma : ℕ → ℤ),
    rho 6 = 8 * sigma 14 + 14 * sigma 13 + 11 * tsigma 10 +
      7 * sigma 12 + 4 * sigma 11 + 6 * tsigma 8 +
      7 * sigma 10 + 8 * sigma 9 + 89 * tsigma 4 +
      14 * tsigma 3 + 32 * sigma 3 + 121 * tsigma 1 -
      10 * sigma 18 - 4 * tsigma 12 - 15 * tsigma 9 -
      15 * tsigma 6 - 12 * sigma 8 - 28 * tsigma 5 -
      12 * sigma 7 - 21 * sigma 6 - 81 * sigma 2 -
      73 * sigma 1 - 51

end Audit.A2892s99
