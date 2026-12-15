import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s15

def chainTerms (n : ℕ) (s : Fin (n + 1) → ℤ) : ℤ :=
  ∑ i : Fin n, s i.castSucc * s i.succ

def chainEndpoint (n : ℕ) (s : Fin (n + 1) → ℤ) : Prop :=
  ∀ i, s i = 1 ∨ s i = -1

def freeChainValue
    (n : ℕ) (freeA freeB : Bool)
    (fixedA fixedB : ℤ) (s : Fin (n + 1) → ℤ) : Prop :=
  chainEndpoint n s ∧
    (freeA = true ∨ s 0 = fixedA) ∧
    (freeB = true ∨ s (Fin.last n) = fixedB)

def evenChainRange (n : ℕ) (u : ℤ) : Prop :=
  ∃ r : ℤ, u = -(n : ℤ) + 2 * r ∧ 0 ≤ r ∧ r ≤ (n : ℤ)

def claim_1 : Prop :=
  ∀ (n : ℕ) (freeA freeB : Bool) (fixedA fixedB u : ℤ),
    freeA = true ∨ freeB = true →
    (fixedA = 1 ∨ fixedA = -1) →
    (fixedB = 1 ∨ fixedB = -1) →
    ((∃ s : Fin (n + 1) → ℤ, freeChainValue n freeA freeB fixedA fixedB s ∧
      chainTerms n s = u) ↔ evenChainRange n u)

end Audit.A3489s15
