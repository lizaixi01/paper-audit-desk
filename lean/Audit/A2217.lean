import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Rat.Defs

set_option autoImplicit false

namespace Audit.A2217

open Polynomial

def eZero : ℚ := 1

def momentZero : ℚ := 1

noncomputable def fZero : ℚ[X] := 1

noncomputable def fZeroHigher : ℚ[X] := 1

def claim_1 : Prop :=
  Polynomial.derivative fZero = C momentZero * fZeroHigher

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) h
  simp [fZero, fZeroHigher, momentZero] at h0

end Audit.A2217
