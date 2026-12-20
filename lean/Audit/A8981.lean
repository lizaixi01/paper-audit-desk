import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8981

noncomputable def realRootCountA7280 (P : Polynomial ℤ) : ℕ :=
  (P.map (Int.castRingHom ℝ)).roots.toFinset.card

def goodPolyA7280 (n r : ℕ) (S : Finset ℕ) (P : Polynomial ℤ) : Prop :=
  P.Monic ∧ P.natDegree = n ∧ Irreducible P ∧
    realRootCountA7280 P = r ∧ Squarefree P.discr ∧
    ∀ p ∈ S, ¬ ((p : ℤ) ∣ P.discr)

noncomputable def discSetA7280 (n r : ℕ) (S : Finset ℕ) (N : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
    (fun d => ∃ P : Polynomial ℤ, goodPolyA7280 n r S P ∧ P.discr = d)

def claim_1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), 2 ≤ n → (∀ p ∈ S, p.Prime) →
    ∃ c : ℝ, 0 < c ∧
      ∀ (r s : ℕ), r + 2 * s = n →
        Set.Infinite {P : Polynomial ℤ | goodPolyA7280 n r S P} ∧
          ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            c * (N : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) ≤
              ((discSetA7280 n r S N).card : ℝ)

end Audit.A8981
