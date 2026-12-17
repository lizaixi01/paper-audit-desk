import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4248s1

open scoped Classical

/-- Disjoint union of `m` copies of the complete bipartite graph `K_{d,d}`. -/
def kddUnion (d m : ℕ) : SimpleGraph (Fin m × Bool × Fin d) where
  Adj u v := u.1 = v.1 ∧ u.2.1 ≠ v.2.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- `S` is an independent set of a simple graph `G`. -/
def IsIndepFinset {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

/-- Introduction of arXiv:1204.6595v3:
The number of independent sets in m disjoint copies of K_{d,d}
(a d-regular graph on 2 * d * m vertices) equals (2 ^ (d + 1) - 1) ^ m. -/
def claim_1 : Prop :=
  ∀ d m : ℕ,
    (Finset.univ.filter (fun S : Finset (Fin m × Bool × Fin d) =>
      IsIndepFinset (kddUnion d m) S)).card = (2 ^ (d + 1) - 1) ^ m

end Audit.A4248s1
