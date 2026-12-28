import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Logic.Relation

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10340s1

-- arXiv 1005.5171v1, Lemma 3.3, p.4. Directed edges are ordered pairs.
def pathAcyclic50 {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ v : Fin n, ¬ Relation.TransGen (fun i j => i ∈ S ∧ j ∈ S ∧ (i,j) ∈ E) v v

-- [REPAIR] IMPLICIT_GUARD: p.3 fixes sufficiently large n and binary logarithms. The positive density parameter is below one so that the denominator is positive. The threshold is taken uniform in the density parameter, which varies on p.7. A threshold depending on it would be a different reading. No lower cutoff depending on n is imposed.
-- [REPAIR] CONVENTION: p.3 suppresses rounding. A guaranteed size is a lower bound, consistent with the maximum-set argument on p.4.
def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ E : Finset (Fin n × Fin n),
      (∀ i j, (i,j) ∈ E → (j,i) ∉ E) →
      (E.card : ℝ) ≤ ε * (n : ℝ)^2 →
      ∃ S : Finset (Fin n), pathAcyclic50 E S ∧
        c * Real.logb 2 n / (ε * Real.logb 2 (1 / ε)) ≤ (S.card : ℝ)

end Audit.A10340s1
