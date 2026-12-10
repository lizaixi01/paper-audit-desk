import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1939

def tracePositive {n : Nat} (x : Fin n → ℝ) : ℝ :=
  ∑ i, max (x i) 0

def traceNorm {n : Nat} (x : Fin n → ℝ) : ℝ :=
  ∑ i, |x i|

def claim_1 : Prop :=
  ∀ (n : Nat) (x y : Fin n → ℝ),
    |tracePositive x-tracePositive y| ≤ traceNorm (fun i => x i-y i)

def claim_2 : Prop :=
  ∀ (n : Nat) (a b x : Fin n → ℝ) (g t : ℝ), 1 ≤ g → t ≠ 0 →
    |tracePositive (fun i => a i-g*(b i+t*x i))-tracePositive (fun i => a i-g*b i)| /
      (|t| * g) ≤ traceNorm x

end Audit.A1939
