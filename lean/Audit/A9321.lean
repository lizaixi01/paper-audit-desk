import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9321

/-- The l_p norm of a real vector, as a finite sum over a given finite index set. -/
noncomputable def lpNormOn {ι : Type} (p : ℝ) (s : Finset ι) (x : ι → ℝ) : ℝ :=
  (∑ i ∈ s, |x i| ^ p) ^ (1 / p)

/-- Lemma 2.4 (multiple Minkowski inequality), as printed: the equality
condition quantifies over i, j in [n], where n is the dimension, not over
[k]. The printed clause only refers to defined vectors x^i when n ≤ k, so
the statement is restricted to 1 ≤ n ≤ k instead of silently correcting
[n] to [k]. -/
def claim_1 : Prop :=
  ∀ (k n : ℕ) (p : ℝ), 2 ≤ k → 1 ≤ n → ∀ hnk : n ≤ k, 1 < p →
    ∀ x : Fin k → Fin n → ℝ,
      (∀ i j, 0 ≤ x i j) →
        lpNormOn p Finset.univ (∑ i : Fin k, x i) ≤ ∑ i : Fin k, lpNormOn p Finset.univ (x i) ∧
          ((∀ i : Fin k, x i ≠ 0) →
            (lpNormOn p Finset.univ (∑ i : Fin k, x i) =
                ∑ i : Fin k, lpNormOn p Finset.univ (x i) ↔
              ∃ α : Fin n → Fin n → ℝ,
                (∀ i j : Fin n, i ≠ j → 0 < α i j) ∧
                  ∀ i j : Fin n, i ≠ j →
                    x ⟨i.val, lt_of_lt_of_le i.isLt hnk⟩ =
                      α i j • x ⟨j.val, lt_of_lt_of_le j.isLt hnk⟩))

end Audit.A9321
