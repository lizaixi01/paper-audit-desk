import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7736

open scoped BigOperators

/-- The l_p norm of a real vector, as a finite sum over a given finite index set. -/
noncomputable def lpNormOn {ι : Type} (p : ℝ) (s : Finset ι) (x : ι → ℝ) : ℝ :=
  (∑ i ∈ s, |x i| ^ p) ^ (1 / p)

/-- Lemma 2.4 (Multiple Minkowski inequality): for k at least 2 nonnegative vectors
and p > 1, the p-norm of the sum is at most the sum of the p-norms; when all vectors
are nonzero, equality holds exactly when there are positive numbers alpha_{i,j},
indexed by i, j in [n] (n the dimension), with x^i = alpha_{i,j} x^j. -/
def claim_5 : Prop :=
  ∀ (k : ℕ) (ι : Type) [Fintype ι] (p : ℝ), 2 ≤ k → 1 < p →
    ∀ x : Fin k → ι → ℝ,
      (∀ i j, 0 ≤ x i j) →
        lpNormOn p Finset.univ (∑ i : Fin k, x i) ≤ ∑ i : Fin k, lpNormOn p Finset.univ (x i) ∧
          ((∀ i : Fin k, x i ≠ 0) →
            (lpNormOn p Finset.univ (∑ i : Fin k, x i) =
                ∑ i : Fin k, lpNormOn p Finset.univ (x i) ↔
              ∃ α : Fin (Fintype.card ι) → Fin (Fintype.card ι) → ℝ,
                (∀ i j : Fin (Fintype.card ι), i ≠ j → 0 < α i j) ∧
                  ∀ i j : Fin (Fintype.card ι), i ≠ j → ∀ (hi : i.val < k) (hj : j.val < k),
                    x ⟨i.val, hi⟩ = α i j • x ⟨j.val, hj⟩))

end Audit.A7736
