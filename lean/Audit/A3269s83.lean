import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3269s83

def distOnNonzero (p : ℕ) [Fact p.Prime] (U V : Polynomial (ZMod p)) : ℕ :=
  Fintype.card {x : ZMod p // x ≠ 0 ∧ Polynomial.eval x U ≠ Polynomial.eval x V}

def isDeepHole (p : ℕ) [Fact p.Prime] (k : ℕ) (U : Polynomial (ZMod p)) : Prop :=
  (∀ V : Polynomial (ZMod p), V.natDegree ≤ k - 1 →
    (p - 1) - k ≤ distOnNonzero p U V) ∧
  (∃ V : Polynomial (ZMod p), V.natDegree ≤ k - 1 ∧
    distOnNonzero p U V = (p - 1) - k)

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∀ (k : ℕ), 1 ≤ k → k ≤ p - 2 →
    ∀ (U : Polynomial (ZMod p)), U.natDegree ≤ (p - 1) - 1 →
      (U.natDegree = k ↔ isDeepHole p k U)

end Audit.A3269s83
