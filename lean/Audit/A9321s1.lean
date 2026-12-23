import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9321s1

noncomputable def normP9321 {n : ℕ} (p : ℝ) (z : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, |z i| ^ p) ^ (1 / p)

-- arXiv:1910.12474v3, Lemma 2.4, with the nonnegative orthant of Lemma 2.2.
def claim_1 : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ) (p : ℝ),
    (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → 1 < p →
    normP9321 p (x + y) ≤ normP9321 p x + normP9321 p y ∧
    (x ≠ 0 → y ≠ 0 →
      (normP9321 p (x + y) = normP9321 p x + normP9321 p y ↔
        ∃ α : ℝ, 0 < α ∧ x = α • y))

end Audit.A9321s1
