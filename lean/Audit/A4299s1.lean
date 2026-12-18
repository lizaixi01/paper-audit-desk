import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4299s1

open scoped Classical

/-- The r-partite Turán graph T_r(n) on Fin n: two vertices are adjacent iff
they lie in different residue classes modulo r. -/
def turanGraph (n r : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.val % r ≠ v.val % r
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Number of s-cliques in a finite simple graph G on Fin n. -/
noncomputable def cliqueCount {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard s).filter
    (fun S => ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v)).card

/-- The clique number of G equals r: G contains an r-clique and no (r + 1)-clique. -/
def HasCliqueNumber {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  (∃ S : Finset (Fin n), S.card = r ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∧
  (∀ S : Finset (Fin n), S.card = r + 1 → ¬ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v))

/-- Zykov's inequality as cited in the proof of Theorem 1 of arXiv:math/0612461v2 (p. 3):
If the clique number of an n-vertex graph G is r, then k_s(G) < k_s(T_r(n)) for every
2 ≤ s ≤ r, unless G is isomorphic to the Turán graph T_r(n). -/
def claim_1 : Prop :=
  ∀ (n r : ℕ), 1 ≤ r →
    ∀ (G : SimpleGraph (Fin n)),
      HasCliqueNumber G r →
      ¬ Nonempty (G ≃g turanGraph n r) →
      ∀ s : ℕ, 2 ≤ s → s ≤ r →
        cliqueCount G s < cliqueCount (turanGraph n r) s

end Audit.A4299s1
