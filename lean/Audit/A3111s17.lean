import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s17

open scoped BigOperators Classical

abbrev IncidenceMatrix (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ

def simpleIncidence {n m : ℕ} (N : IncidenceMatrix n m) : Prop :=
  (∀ e, ∃ u v : Fin n, u ≠ v ∧ ∀ i, N i e = if i = u ∨ i = v then 1 else 0) ∧
  Function.Injective N.col

noncomputable def degreeMatrix {n m : ℕ} (N : IncidenceMatrix n m) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun u => ∑ e, N u e
noncomputable def adjacency {n m : ℕ} (N : IncidenceMatrix n m) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun u v => if u = v then 0 else ∑ e, N u e * N v e
noncomputable def signlessLaplacian {n m : ℕ} (N : IncidenceMatrix n m) :
    Matrix (Fin n) (Fin n) ℝ := degreeMatrix N + adjacency N

def adjacent {n m : ℕ} (N : IncidenceMatrix n m) (u v : Fin n) : Prop :=
  u ≠ v ∧ ∃ e, N u e = 1 ∧ N v e = 1

def connected {n m : ℕ} (N : IncidenceMatrix n m) : Prop :=
  ∀ P : Fin n → Prop,
    (∀ u v, adjacent N u v → P u → P v) → ∀ u, P u → ∀ v, P v

def bipartite {n m : ℕ} (N : IncidenceMatrix n m) : Prop :=
  ∃ sign : Fin n → ℝ,
    (∀ u, sign u = 1 ∨ sign u = -1) ∧
    ∀ u v, adjacent N u v → sign u + sign v = 0

def cycleIncidence (k : ℕ) (i j : Fin k) : ℝ :=
  if ((i : ℕ) = (j : ℕ) ∨ ((i : ℕ) = (j : ℕ)+1 ∧ (j : ℕ)+1 < k) ∨
     ((j : ℕ)+1 = k ∧ (i : ℕ) = 0) : Prop) then 1 else 0


abbrev Selected (m k : ℕ) := {S : Finset (Fin m) // S.card = k}
def columnSelection {n m k : ℕ} (N : IncidenceMatrix n m) (S : Selected m k) : IncidenceMatrix n k :=
  N.submatrix id (fun j => (S.val.orderIsoOfFin S.property j : Fin m))
def principalMinor {n : ℕ} (Q : IncidenceMatrix (n+1) (n+1)) (i : Fin (n+1)) :=
  Q.submatrix i.succAbove i.succAbove
noncomputable def spanningTrees {n m : ℕ} (N : IncidenceMatrix (n+1) m) : ℕ :=
  Set.ncard {S : Selected m n | connected (columnSelection N S)}

def cyclicSubgraph {n m : ℕ} (N : IncidenceMatrix n m) (S : Finset (Fin m))
    (V : Finset (Fin n)) (r : ℕ) : Prop :=
  ∃ (v : Fin (r+3) ↪ Fin n) (e : Fin (r+3) ↪ Fin m),
    V = Finset.univ.image v ∧ S = Finset.univ.image e ∧
    ∀ i j, N (v i) (e j) = cycleIncidence (r+3) i j
def oddCycle {n m : ℕ} (N : IncidenceMatrix n m) : Prop :=
  ∃ r, cyclicSubgraph N Finset.univ Finset.univ r ∧ Odd (r+3)
def orderedSpectrum {n : ℕ} (Q : IncidenceMatrix n n) (xs : Fin n → ℝ) : Prop :=
  Monotone xs ∧ ∀ t : ℝ, (t • (1:IncidenceMatrix n n)-Q).det = ∏ i, (t-xs i)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → ∀ N : IncidenceMatrix (n+1) m,
    simpleIncidence N → connected N →
    ∀ x, orderedSpectrum (signlessLaplacian N) x →
    let score := (∑ i, (principalMinor (signlessLaplacian N) i).det)/(n+1 : ℝ)
    let t : ℝ := spanningTrees N
    (∏ j : Fin n, x j.castSucc)/(n+1 : ℝ) = score ∧
    score ≥ t ∧ (score = t ↔ oddCycle N ∨ bipartite N) ∧
    ∀ i, (principalMinor (signlessLaplacian N) i).det ≥ t ∧
      ((principalMinor (signlessLaplacian N) i).det = t ↔
        ∀ S V r, cyclicSubgraph N S V r → Odd (r+3) → i ∈ V)

end Audit.A3111s17
