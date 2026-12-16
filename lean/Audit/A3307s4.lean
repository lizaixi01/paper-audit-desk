import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s4

/-- Lemma 2.1 of Moreira-Richter-Robertson (arXiv:1803.00498v6):
Fix $A \subset \N$. There are non-principal ultrafilters $\ultra{p}$ and $\ultra{q}$ with the
property that $A \in \ultra{p} + \ultra{q}$ and $A \in \ultra{q} + \ultra{p}$ if and only if
there are infinite sets $B, C \subset \N$ with $B + C \subset A$. -/
def claim_1 : Prop :=
  ∀ A : Set ℕ,
    (∃ p q : Ultrafilter ℕ,
      (∀ n : ℕ, p ≠ (pure n : Ultrafilter ℕ)) ∧
      (∀ n : ℕ, q ≠ (pure n : Ultrafilter ℕ)) ∧
      {n : ℕ | {m : ℕ | n + m ∈ A} ∈ q} ∈ p ∧
      {n : ℕ | {m : ℕ | n + m ∈ A} ∈ p} ∈ q) ↔
    (∃ B C : Set ℕ,
      B.Infinite ∧ C.Infinite ∧
      (∀ b ∈ B, ∀ c ∈ C, b + c ∈ A))

end Audit.A3307s4
