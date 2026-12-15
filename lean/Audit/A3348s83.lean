import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s83

def interpDegEq (p : ℕ) [Fact p.Prime] (n k : ℕ) (xs : Fin n → ZMod p) (u : Fin n → ZMod p) : Prop :=
  ∃ P : Polynomial (ZMod p), (∀ i, Polynomial.eval (xs i) P = u i) ∧ P.natDegree ≤ n - 1 ∧ P.natDegree = k

def isDeepHole (p : ℕ) [Fact p.Prime] (n k : ℕ) (xs : Fin n → ZMod p) (u : Fin n → ZMod p) : Prop :=
  ∃ P : Polynomial (ZMod p), (∀ i, Polynomial.eval (xs i) P = u i) ∧ P.natDegree ≤ n - 1 ∧
    (∀ f : Polynomial (ZMod p), f.natDegree ≤ k - 1 → n - k ≤ (P - f).natDegree) ∧
    (∃ f : Polynomial (ZMod p), f.natDegree ≤ k - 1 ∧ (P - f).natDegree = n - k)

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ), n = p - 1 → 1 ≤ k → k ≤ n →
    ∀ xs : Fin n → ZMod p, Function.Injective xs →
      (∀ a : ZMod p, a ≠ 0 ↔ ∃ i, xs i = a) →
      ∀ u : Fin n → ZMod p, interpDegEq p n k xs u ↔ isDeepHole p n k xs u

end Audit.A3348s83
