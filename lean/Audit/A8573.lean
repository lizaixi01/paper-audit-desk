import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8573

open scoped BigOperators

-- Fixed formalisation of Theorem 1 and Theorem 3 of arXiv:1008.3646.
-- The only change from the disputed A7281 versions is in SwapConfig:
-- the induced subgraph on A' together with B is a complete bipartite
-- graph, so A' itself must be independent, as the printed text requires.
-- claim_1 is Theorem 1 and claim_2 is Theorem 3 in this package.

noncomputable def invSqrtDeg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : V → ℝ := by
  classical
  exact fun v => if G.degree v = 0 then 0 else (Real.sqrt (G.degree v : ℝ))⁻¹

noncomputable def normLap {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact Matrix.diagonal (invSqrtDeg G) * G.lapMatrix ℝ * Matrix.diagonal (invSqrtDeg G)

def Cospectral {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V) : Prop :=
  (normLap G).charpoly = (normLap H).charpoly

noncomputable def adjMat {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact G.adjMatrix ℝ

noncomputable def degMat {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact G.degMatrix ℝ

noncomputable def CospectralAtD {V : Type} [Fintype V] [DecidableEq V] (t : ℝ) (G H : SimpleGraph V) : Prop :=
  (adjMat G + t • degMat G).charpoly = (adjMat H + t • degMat H).charpoly

def AdjCospectral {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V) : Prop :=
  (adjMat G).charpoly = (adjMat H).charpoly

def cliqueOn {V : Type} (B : Set V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ x ∈ B ∧ y ∈ B

def addClique {V : Type} (G : SimpleGraph V) (B : Set V) : SimpleGraph V := G ⊔ cliqueOn B

def IsPartition4 {V : Type} (A A' B C : Set V) : Prop :=
  A ∩ A' = ∅ ∧ A ∩ B = ∅ ∧ A ∩ C = ∅ ∧ A' ∩ B = ∅ ∧ A' ∩ C = ∅ ∧ B ∩ C = ∅ ∧
    ∀ v : V, v ∈ A ∪ A' ∪ B ∪ C

def SwapConfig {V : Type} (G P : SimpleGraph V) (A A' B C : Set V) : Prop :=
  IsPartition4 A A' B C ∧
  (∀ x ∈ A', ∀ y ∈ A', ¬ G.Adj x y) ∧
  (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) ∧
  (∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y) ∧
  (∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) ∧
  (∀ x ∈ A, ∀ y ∈ C, ¬ G.Adj x y) ∧
  (∀ x ∈ A', ∀ y ∈ C, ¬ G.Adj x y) ∧
  (∀ x ∈ A', ∀ y ∈ B, G.Adj x y) ∧
  (∀ x ∈ B ∪ C, ∀ y ∈ B ∪ C, (G.Adj x y ↔ P.Adj x y))

def BipartiteBetween {V : Type} (P : SimpleGraph V) (B C : Set V) : Prop :=
  ∀ x y : V, P.Adj x y → (x ∈ B ∧ y ∈ C) ∨ (x ∈ C ∧ y ∈ B)

def RegularOn {V : Type} [Fintype V] [DecidableEq V] (P : SimpleGraph V) (S : Set V) (k : ℕ) : Prop := by
  classical
  exact ∀ v ∈ S, P.degree v = k

noncomputable def eigDimOn {V : Type} [Fintype V] [DecidableEq V] (L : Matrix V V ℝ) (S B : Set V) (mu : ℝ) : ℕ := by
  classical
  exact Fintype.card B - ((L - mu • (1 : Matrix V V ℝ)).submatrix (fun v : S => v.val) (fun v : B => v.val)).rank

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P1 P2 G1 G2 : SimpleGraph V) (A A' B C : Set V) (k : ℕ),
    SwapConfig G1 P1 A A' B C →
    SwapConfig G2 P2 A A' B C →
    (∀ x ∈ A ∪ A', ∀ y ∈ A ∪ A', (G1.Adj x y ↔ G2.Adj x y)) →
    BipartiteBetween P1 B C →
    BipartiteBetween P2 B C →
    RegularOn P1 B k →
    RegularOn P2 B k →
    Cospectral P1 P2 →
    Cospectral G1 G2 ∧
      (eigDimOn (normLap P1) (B ∪ C) B 1 = eigDimOn (normLap P2) (B ∪ C) B 1 →
        Cospectral (addClique G1 B) (addClique G2 B))

def claim_2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P1 P2 G1 G2 : SimpleGraph V) (A A' B C : Set V) (k l : ℕ),
    SwapConfig G1 P1 A A' B C →
    SwapConfig G2 P2 A A' B C →
    (∀ x ∈ A ∪ A', ∀ y ∈ A ∪ A', (G1.Adj x y ↔ G2.Adj x y)) →
    BipartiteBetween P1 B C →
    BipartiteBetween P2 B C →
    RegularOn P1 B k →
    RegularOn P2 B k →
    RegularOn P1 C l →
    RegularOn P2 C l →
    AdjCospectral P1 P2 →
    eigDimOn (adjMat P1) (B ∪ C) B 0 = eigDimOn (adjMat P2) (B ∪ C) B 0 →
    (∀ t : ℝ, CospectralAtD t G1 G2) ∧
    (∀ t : ℝ, CospectralAtD t (addClique G1 B) (addClique G2 B))

end Audit.A8573
