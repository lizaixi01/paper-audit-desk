import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s23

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

def oddCycleEdges {n m : ℕ} (N : IncidenceMatrix n m) : Set (Finset (Fin m)) :=
  { S | ∃ V r,
    (∃ (v : Fin (r+3) ↪ Fin n) (e : Fin (r+3) ↪ Fin m),
      V = Finset.univ.image v ∧ S = Finset.univ.image e ∧
      ∀ i j, N (v i) (e j) = cycleIncidence (r+3) i j) ∧ Odd (r+3) }

def oddUnicyclic {n m : ℕ} (N : IncidenceMatrix n m) : Prop :=
  connected N ∧ m = n ∧ (oddCycleEdges N).Nonempty

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n m : ℕ), 0 < n → ∀ N : IncidenceMatrix n m, simpleIncidence N →
    let oc : ℝ := (oddCycleEdges N).ncard
    let q := (signlessLaplacian N).det / 4
    (q = oc ↔ bipartite N ∨ oddUnicyclic N) ∧ oc ≤ q

end Audit.A3111s23
