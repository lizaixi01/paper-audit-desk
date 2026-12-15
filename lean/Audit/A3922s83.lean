import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3922s83

def IsInterp {p : ℕ} (u : {x : ZMod p // x ≠ 0} → ZMod p) (U : Polynomial (ZMod p)) : Prop :=
  ∀ x : {x : ZMod p // x ≠ 0}, Polynomial.eval (↑x) U = u x
def DegEq {p : ℕ} (u : {x : ZMod p // x ≠ 0} → ZMod p) (k : ℕ) : Prop :=
  ∃ U : Polynomial (ZMod p), IsInterp u U ∧ U.natDegree < p - 1 ∧ U.natDegree = k
def DeepHole {p : ℕ} (u : {x : ZMod p // x ≠ 0} → ZMod p) (k : ℕ) : Prop :=
  ∃ U : Polynomial (ZMod p), IsInterp u U ∧ U.natDegree < p - 1 ∧
    (∀ f : Polynomial (ZMod p), f.natDegree < k → p - 1 - k ≤ (U - f).natDegree) ∧
    ∃ f : Polynomial (ZMod p), f.natDegree < k ∧ (U - f).natDegree = p - 1 - k
def claim_1 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k : ℕ), 1 ≤ k → k < p - 1 →
    ∀ (u : {x : ZMod p // x ≠ 0} → ZMod p), DegEq u k ↔ DeepHole u k

end Audit.A3922s83
