import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s40

structure PaperGraph (n : ℕ) where
  Adj : Fin n → Fin n → Bool
  symmetric : ∀ v w : Fin n, Adj v w = Adj w v
  loopless : ∀ v : Fin n, Adj v v = false

def commonNeighbors (n : ℕ) (G : PaperGraph n) (v w : Fin n) : ℕ :=
  ∑ x : Fin n, if G.Adj v x && G.Adj w x then 1 else 0

def HasNoBook (n : ℕ) (G : PaperGraph n) (k : ℕ) : Prop :=
  ∀ v w : Fin n, G.Adj v w = true →
    commonNeighbors n G v w ≤ k

def HasNoKTwo (n : ℕ) (G : PaperGraph n) (l : ℕ) : Prop :=
  ∀ v w : Fin n, v ≠ w → commonNeighbors n G v w ≤ l

def adjacencyMatrix (n : ℕ) (G : PaperGraph n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.Adj i j then 1 else 0

def matrixC (n : ℕ) (G : PaperGraph n) (k l : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    (∑ x : Fin n,
      adjacencyMatrix n G i x * adjacencyMatrix n G x j)
      - ((k : ℝ) + 1 - (l : ℝ)) * adjacencyMatrix n G i j
      - if i = j then ((n : ℝ) - 1) * (l : ℝ) else 0

def rowSum (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, M i j

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : PaperGraph n) (k l : ℕ),
    0 ≤ k → k ≤ l →
    HasNoBook n G k → HasNoKTwo n G l →
    ∀ i : Fin n, rowSum n (matrixC n G k l) i ≤ 0

end Audit.A3835s40
