import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11137s1

open Finset

noncomputable def finitePart (i : ℕ) : ℝ :=
  ((2*i-2).factorial : ℝ) /
    (((i-1).factorial : ℝ) * (i.factorial : ℝ) * 2^(2*i-1)) * (3/4 : ℝ)^i

noncomputable def coeffB (m : ℕ) : ℝ :=
  if m = 0 then 1 else if m = 1 then -(1/3 : ℝ) else
    (-1 : ℝ)^m * 4^(m-1) / 3^m * (1 - 8 * ∑ i ∈ Icc 2 m, finitePart i)

noncomputable def seriesPart (m k : ℕ) : ℝ :=
  ((2*k+2*m-1).factorial : ℝ) /
    (((k+m-1).factorial : ℝ) * ((k+m+1).factorial : ℝ)) * (3/16 : ℝ)^k

noncomputable def coeffBeta (m : ℕ) : ℝ :=
  if m = 0 then 1 else if m = 1 then -(1/3 : ℝ) else
    3 * (-1 : ℝ)^m / 2^(2*m+1) * ∑' k, seriesPart m k

def claim_1 : Prop :=
  ∀ m : ℕ, (2 ≤ m → Summable (seriesPart m)) ∧ coeffB m = coeffBeta m

end Audit.A11137s1
