import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s7

def IsFixedSpin (N m : Nat) (i : Nat) : Bool :=
  i < m || (0 < N && N - m ≤ i)

def IsSpinSequence (N : Nat) (s : Nat → Int) : Prop :=
  ∀ i, i < N → s i = 1 ∨ s i = -1

def Correlation (N k : Nat) (s : Nat → Int) : Int :=
  ∑ i ∈ Finset.range (N - k), s i * s (i + k)

def FixedCorrelation (N m k : Nat) (s : Nat → Int) : Int :=
  ∑ i ∈ Finset.range (N - k),
    if IsFixedSpin N m i && IsFixedSpin N m (i + k) then s i * s (i + k) else 0

def FreeProductCount (N m k : Nat) : Int :=
  (N : Int) - (k : Int) - 2 * max ((m : Int) - (k : Int)) 0 -
    max ((k : Int) - (N : Int) + 2 * (m : Int)) 0

def ParityBound (N k : Nat) : Int :=
  ((N : Int) - (k : Int)) % 2

def FreeCorrelationValues (N m k : Nat) (s : Nat → Int) : Set Int :=
  {x | ∃ t : Nat → Int,
    (∀ i, i < N → t i = 1 ∨ t i = -1) ∧
    (∀ i, i < N → IsFixedSpin N m i = true → t i = s i) ∧
    x = abs (Correlation N k t)}

noncomputable def FreeCorrelationMinimum (N m k : Nat) (s : Nat → Int) : Int :=
  sInf (FreeCorrelationValues N m k s)

def claim_1 : Prop :=
  ∀ N m k : Nat, ∀ s : Nat → Int,
    0 < N →
    m ≤ N / 2 →
    k < N →
    IsSpinSequence N s →
    (k ≥ N - m → FixedCorrelation N m k s = Correlation N k s) ∧
    max (ParityBound N k)
      (abs (FixedCorrelation N m k s) - FreeProductCount N m k) ≤
      FreeCorrelationMinimum N m k s

end Audit.A3489s7
