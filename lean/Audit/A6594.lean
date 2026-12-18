import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6594

noncomputable def marginal {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  let S := Finset.univ.filter fun j => σ j < σ i
  v (insert i S) - v S

noncomputable def shapleyMean {n : ℕ} (X : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  (∑ σ, X σ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

noncomputable def spanMC {n : ℕ} (X : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty X - Finset.univ.inf' Finset.univ_nonempty X

noncomputable def tailMC {n : ℕ} (X : Equiv.Perm (Fin n) → ℝ) (m : ℕ) (ε : ℝ) : ℝ :=
  let Ω := Fin m → Equiv.Perm (Fin n)
  ((Finset.univ.filter fun ω : Ω =>
    ε ≤ |(∑ j, X (ω j)) / (m : ℝ) - shapleyMean X|).card : ℝ) / (Fintype.card Ω : ℝ)

def claim_1 : Prop :=
  ∀ (v : ∀ n : ℕ, Finset (Fin (n+1)) → ℝ) (i : ∀ n : ℕ, Fin (n+1)) (f : ℕ → ℝ),
    (∀ k : ℕ, 0 < k → 0 < f k ∧ f k < 1) →
    let X := fun n => marginal (v n) (i n)
    (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      |shapleyMean (X n)| ≤ C * (spanMC (X n) * f (n+1) * Real.log ((n : ℝ)+1))) →
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ n : ℕ, shapleyMean (X n) ≠ 0 →
      ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε →
        tailMC (X n) m ε ≤ d * Real.exp (-c * (m : ℝ) * ε^2 / shapleyMean (X n))

end Audit.A6594
