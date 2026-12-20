import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8778

open scoped BigOperators

noncomputable def binEntropy (x : ℝ) : ℝ :=
  - x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)

noncomputable def gammaConst : ℝ :=
  sSup {r : ℝ | ∃ eps : ℝ, 0 < eps ∧ eps < 1 / 4 ∧
    r = (1 / 2) * (binEntropy (1 / 2 - eps) + binEntropy (2 * eps))}

def ProgFree {n : ℕ} (A : Finset (Fin n → ZMod 4)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c → a + b ≠ 2 * c

def claim_1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ A : Finset (Fin n → ZMod 4),
    ProgFree A → (A.card : ℝ) ≤ Real.rpow 4 (gammaConst * (n : ℝ))

def claim_2 : Prop :=
  ∀ (n d : ℕ), 1 ≤ n →
    ∀ (F : Type) [Field F] (P : MvPolynomial (Fin n) F) (A : Set (Fin n → F)),
      (∀ i : Fin n, MvPolynomial.degreeOf i P ≤ 1) →
      MvPolynomial.totalDegree P ≤ d →
      A.ncard > 2 * ∑ i ∈ Finset.range (d / 2 + 1), Nat.choose n i →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → MvPolynomial.eval (a - b) P = 0) →
      MvPolynomial.eval 0 P = 0

end Audit.A8778
