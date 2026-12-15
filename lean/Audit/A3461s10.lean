import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s10

def uVert (n : ℕ) : ℕ × Bool := (n, true)

def vVert (n : ℕ) : ℕ × Bool := (n, false)

def Sset (k : ℕ) : Set (Nat × Bool) :=
  (⋃ i ∈ Set.Iio k, {uVert (6 * i + 1), uVert (6 * i + 2), vVert (6 * k + 4), vVert (6 * k + 5)}) ∪ {uVert (6 * k + 1)}

def AdjPrism (k : ℕ) (x y : ℕ × Bool) : Prop :=
  (x.2 = y.2 ∧ (((x.1 % (6 * k + 1)) + 1) % (6 * k + 1) = y.1 % (6 * k + 1) ∨ ((y.1 % (6 * k + 1)) + 1) % (6 * k + 1) = x.1 % (6 * k + 1))) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)

def IsTotalDomPrism (k : ℕ) (S : Set (Nat × Bool)) : Prop :=
  ∀ x : ℕ × Bool, 1 ≤ x.1 → x.1 ≤ 6 * k + 1 → ∃ y ∈ S, AdjPrism k x y

def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → IsTotalDomPrism k (Sset k) ∧ (Sset k).ncard = 4 * k + 1

end Audit.A3461s10
