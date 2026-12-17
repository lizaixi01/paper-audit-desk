import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s12

abbrev RationalExpressions (k : ℕ) := FractionRing (MvPolynomial (Fin k) ℚ)

noncomputable def variableAt {k : ℕ} (i : Fin k) : RationalExpressions k :=
  algebraMap (MvPolynomial (Fin k) ℚ) (RationalExpressions k) (MvPolynomial.X i)

noncomputable def alternatingFactor {k : ℕ} (x : Fin k → RationalExpressions k) : RationalExpressions k :=
  (∏ i, (1 - 2 * x i)) *
    (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j => i < j),
      (x j - x i) * (x j + x i - 1))

noncomputable def residualExpression {k : ℕ} (a : Fin k → ℕ)
    (x : Fin k → RationalExpressions k) : RationalExpressions k :=
  ((∏ i : Fin k, x i ^ (k - a i + i.val + 1)) * alternatingFactor x) /
    (∏ i : Fin k, x i ^ (2*k) * (1 - x i) ^ (2*k))

def claim_1 : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℕ), 0 < k → Antitone a → (∀ i, 2 ≤ a i ∧ a i ≤ k) →
    (∑ σ : Equiv.Perm (Fin k), ∑ ε : Fin k → Bool,
      residualExpression a (fun i => if ε i then 1 - variableAt (σ i) else variableAt (σ i))) = 0

end Audit.A3004s12
