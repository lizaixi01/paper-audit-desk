import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8992

noncomputable def goodPolyA7280C4 (n : ℕ) (S : Finset ℕ) (P : Polynomial ℤ) : Prop :=
  P.Monic ∧ P.natDegree = n ∧ Irreducible P ∧ Squarefree P.discr ∧
    ∀ p ∈ S, ¬ ((p : ℤ) ∣ P.discr)

noncomputable def discSetA7280C4 (n : ℕ) (S : Finset ℕ) (N : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
    (fun d => ∃ P : Polynomial ℤ, goodPolyA7280C4 n S P ∧ P.discr = d)

def claim_1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), 2 ≤ n → (∀ p ∈ S, p.Prime) →
    Set.Infinite {P : Polynomial ℤ | goodPolyA7280C4 n S P} ∧
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        c * (N : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) ≤
          ((discSetA7280C4 n S N).card : ℝ)

end Audit.A8992
