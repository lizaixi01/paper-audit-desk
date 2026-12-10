import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Audit.A1907

def summation (f : Nat → ℚ) (n : Nat) : ℚ :=
  ∑ i ∈ Finset.range n, f (i+1)

def harmonicTerm (p j : Nat) : ℚ := 1/(j:ℚ)^p

def claim_1 : Prop :=
  ∀ p N : Nat, 0 < p →
    summation (harmonicTerm p) N =
      (2:ℚ)^(p-1)*(summation (harmonicTerm p) (2*N) +
        summation (fun j => (-1:ℚ)^j*harmonicTerm p j) (2*N))

def nestedTwo (f g : Nat → ℚ) (n : Nat) : ℚ :=
  summation (fun i => f i * summation g i) n

def claim_2 : Prop :=
  ∀ (f g : Nat → ℚ) (N : Nat),
    summation f N * summation g N =
      nestedTwo f g N + nestedTwo g f N - summation (fun i => f i*g i) N

end Audit.A1907
