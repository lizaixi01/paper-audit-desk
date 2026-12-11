import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

namespace Audit.A2403

open Polynomial

noncomputable def gaussian : Nat → Nat → Polynomial ℚ
  | 0, k => if k=0 then 1 else 0
  | n+1, k =>
      if k=0 then 1 else if k ≤ n+1 then
        gaussian n k + X^(n+1-k)*gaussian n (k-1)
      else 0

def claim_1 : Prop :=
  ∀ m n : Nat, 0 < m →
    (cyclotomic m ℚ)^3 ∣
      gaussian (2*m*n) (m*n) -
        ((gaussian (2*n) n).comp ((X : Polynomial ℚ)^(m*m)) -
          C ((((m:ℚ)^2-1)/12) * ((n:ℚ)^2/2) * (Nat.choose (2*n) n : ℚ)) *
            ((X : Polynomial ℚ)^m-1)^2)

end Audit.A2403
