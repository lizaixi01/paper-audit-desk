import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4299s57

open scoped Classical

/-- The r-partite Turán graph T_r(n) on Fin n. -/
def turanGraph (n r : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.val % r ≠ v.val % r
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Number of s-cliques in a finite simple graph G on Fin n. -/
noncomputable def cliqueCount {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard s).filter
    (fun S => ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v)).card

/-- Claim after equation (6) of arXiv:math/0612461v2 (p. 3):
Equation (6), x^r = ∑_{s=2}^r (s - 1) * k_s(T_r(n)) * x^(r - s), is the characteristic
equation of the Turán graph T_r(n) (characteristic polynomial equals
X^r - ∑_{s=2}^r (s - 1) * k_s(T_r(n)) * X^(r - s)). -/
def claim_1 : Prop :=
  ∀ (n r : ℕ), 1 ≤ r → r ≤ n →
    ((turanGraph n r).adjMatrix ℝ).charpoly =
      Polynomial.X ^ r -
        ∑ s ∈ Finset.Icc 2 r,
          Polynomial.C (((s - 1 : ℕ) : ℝ) * (cliqueCount (turanGraph n r) s : ℝ)) *
            Polynomial.X ^ (r - s)

end Audit.A4299s57
