import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2192s6

open scoped Classical BigOperators

noncomputable def weightedAdjacency {n : ℕ} (T : SimpleGraph (Fin n)) (α : ℝ) :=
  α • Matrix.diagonal (fun v => (T.degree v : ℝ)) + (1-α) • T.adjMatrix ℝ

def generalizedBethe {n : ℕ} (T : SimpleGraph (Fin n)) (root : Fin n) (k : ℕ) (d : Fin k → ℕ) : Prop :=
  2 ≤ k ∧ T.IsTree ∧ (∀ v, T.dist root v < k) ∧
    (∃ v, T.dist root v = k-1) ∧
    ∀ v, ∀ h : k-1-T.dist root v < k, T.degree v = d ⟨k-1-T.dist root v,h⟩

noncomputable def countLevel {n : ℕ} (T : SimpleGraph (Fin n)) (root : Fin n) (k j : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => T.dist root v = k-1-j)).card

noncomputable def tridiagonal (k : ℕ) (d : Fin k → ℕ) (α : ℝ) (j : ℕ) : Matrix (Fin j) (Fin j) ℝ :=
  Matrix.of (fun r c : Fin j =>
    if r.val = c.val then
      if hr : r.val < k then α*(d ⟨r.val,hr⟩:ℝ) else 0
    else if r.val+1=c.val then
      if hr : r.val+1<k then
        if r.val+1=k-1 then (1-α)*Real.sqrt (d ⟨r.val+1,hr⟩:ℝ)
        else (1-α)*Real.sqrt ((d ⟨r.val+1,hr⟩:ℝ)-1)
      else 0
    else if c.val+1=r.val then
      if hc : c.val+1<k then
        if c.val+1=k-1 then (1-α)*Real.sqrt (d ⟨c.val+1,hc⟩:ℝ)
        else (1-α)*Real.sqrt ((d ⟨c.val+1,hc⟩:ℝ)-1)
      else 0
    else 0)

noncomputable def largest {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {μ : ℝ | A.charpoly.IsRoot μ}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n k : ℕ) (T : SimpleGraph (Fin n)) (root : Fin n) (d : Fin k → ℕ) (α : ℝ),
    generalizedBethe T root k d → 0 ≤ α → α < 1 →
    let A := weightedAdjacency T α
    (∀ x : ℝ, Polynomial.rootMultiplicity x A.charpoly =
      ∑ j ∈ Finset.range k, Polynomial.rootMultiplicity x (tridiagonal k d α (j+1)).charpoly) ∧
    largest (tridiagonal k d α k) = largest A ∧
    ∀ x : ℝ, Polynomial.rootMultiplicity x A.charpoly =
      Polynomial.rootMultiplicity x (tridiagonal k d α k).charpoly +
        ∑ j ∈ Finset.range (k-1),
          (countLevel T root k j-countLevel T root k (j+1)) *
            Polynomial.rootMultiplicity x (tridiagonal k d α (j+1)).charpoly

end Audit.A2192s6
