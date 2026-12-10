import Mathlib.Data.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Audit.A1879

def spectralRow (v k lambda mu r d : Int) : Prop :=
  r = lambda-mu+3 ∧ k = 3*r+mu ∧ (r+3)*d = 3*(v-1)-k ∧ 0 < r+3

def claim_1 : Prop :=
  spectralRow 351 140 73 44 32 26 ∧
  spectralRow 375 102 45 21 27 34 ∧
  spectralRow 405 132 63 33 33 30 ∧
  spectralRow 441 88 35 13 25 44 ∧
  spectralRow 476 133 60 28 35 34 ∧
  spectralRow 540 147 66 30 39 35 ∧
  spectralRow 550 162 75 36 42 33 ∧
  spectralRow 575 112 45 16 32 46 ∧
  spectralRow 703 182 81 35 49 37 ∧
  spectralRow 1344 221 88 26 65 56

def shortNorm (v degree mu r : Int) : Prop :=
  ∀ Q tau : Int, 1 ≤ Q → Q ≤ 2 → 0 ≤ tau →
    (degree+3)*tau^2 ≤ v*Q → Q%2 = tau%2 →
    0 ≤ (r+3)*Q+mu*tau^2-(degree+3)*tau →
    Q = 2 ∧ tau = 0

def claim_2 : Prop :=
  shortNorm 375 102 21 27 ∧ shortNorm 441 88 13 25 ∧ shortNorm 575 112 16 32

end Audit.A1879
