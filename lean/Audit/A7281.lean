import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7281

open scoped BigOperators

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

noncomputable def oneOn {V : Type} (S : Set V) : V → ℝ := by
  classical
  exact fun v => if v ∈ S then 1 else 0

noncomputable def bPart {V : Type} (B : Set V) (x : V → ℝ) : V → ℝ := by
  classical
  exact fun v => if v ∈ B then x v else 0

noncomputable def cPart {V : Type} (C : Set V) (x : V → ℝ) : V → ℝ := by
  classical
  exact fun v => if v ∈ C then x v else 0

noncomputable def harmInner {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x y : V → ℝ) : ℝ := by
  classical
  exact ∑ v, y v * x v * (G.degree v : ℝ)

def IsHarmonic {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : V → ℝ) (lam : ℝ) : Prop := by
  classical
  exact Matrix.mulVec (G.lapMatrix ℝ) x = lam • Matrix.mulVec (G.degMatrix ℝ) x

def IsEigen {V : Type} [Fintype V] (L : Matrix V V ℝ) (x : V → ℝ) (lam : ℝ) : Prop :=
  Matrix.mulVec L x = lam • x

def IsAdjEigen {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : V → ℝ) (lam : ℝ) : Prop :=
  Matrix.mulVec (adjMat G) x = lam • x

def cliqueOn {V : Type} (B : Set V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ x ∈ B ∧ y ∈ B

def addClique {V : Type} (G : SimpleGraph V) (B : Set V) : SimpleGraph V := G ⊔ cliqueOn B

def IsPartition4 {V : Type} (A A' B C : Set V) : Prop :=
  A ∩ A' = ∅ ∧ A ∩ B = ∅ ∧ A ∩ C = ∅ ∧ A' ∩ B = ∅ ∧ A' ∩ C = ∅ ∧ B ∩ C = ∅ ∧
    ∀ v : V, v ∈ A ∪ A' ∪ B ∪ C

def SwapConfig {V : Type} (G P : SimpleGraph V) (A A' B C : Set V) : Prop :=
  IsPartition4 A A' B C ∧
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
    (P : SimpleGraph V) (B C : Set V) (k : ℕ),
    B ∪ C = Set.univ →
    B ∩ C = ∅ →
    BipartiteBetween P B C →
    RegularOn P B k →
    (∀ x : V → ℝ, IsEigen (normLap P) x 1 →
      IsEigen (normLap P) (bPart B x) 1 ∧ IsEigen (normLap P) (cPart C x) 1) ∧
    (∀ (x : V → ℝ) (lam : ℝ), IsEigen (normLap P) x lam →
      IsEigen (normLap P) (bPart B x - cPart C x) (2 - lam)) ∧
    (∀ (m : ℕ) (hm : 2 ≤ m) (x : Fin m → V → ℝ) (lam : Fin m → ℝ),
      (∀ i, IsHarmonic P (x i) (lam i)) →
      x ⟨0, by omega⟩ = oneOn B + oneOn C →
      x ⟨m - 1, by omega⟩ = oneOn B - oneOn C →
      (∀ i j, i ≠ j → harmInner P (x i) (x j) = 0) →
      ∀ i : Fin m, 1 ≤ i.val → i.val + 2 ≤ m →
        harmInner P (bPart B (x i)) (oneOn B) = 0 ∧
        harmInner P (cPart C (x i)) (oneOn C) = 0 ∧
        (∑ v, bPart B (x i) v) = 0)

def claim_3 : Prop :=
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

def claim_4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P : SimpleGraph V) (B C : Set V) (k l : ℕ),
    B ∪ C = Set.univ →
    B ∩ C = ∅ →
    BipartiteBetween P B C →
    RegularOn P B k →
    RegularOn P C l →
    (∀ x : V → ℝ, IsAdjEigen P x 0 →
      IsAdjEigen P (bPart B x) 0 ∧ IsAdjEigen P (cPart C x) 0) ∧
    (∀ (x : V → ℝ) (lam : ℝ), IsAdjEigen P x lam →
      IsAdjEigen P (bPart B x - cPart C x) (-lam)) ∧
    (∀ (m : ℕ) (hm : 2 ≤ m) (x : Fin m → V → ℝ) (lam : Fin m → ℝ),
      (∀ i, IsAdjEigen P (x i) (lam i)) →
      x ⟨0, by omega⟩ = (Real.sqrt (k : ℝ)) • oneOn B + (Real.sqrt (l : ℝ)) • oneOn C →
      x ⟨m - 1, by omega⟩ = (Real.sqrt (k : ℝ)) • oneOn B - (Real.sqrt (l : ℝ)) • oneOn C →
      (∀ i j, i ≠ j → (∑ v, x i v * x j v) = 0) →
      ∀ i : Fin m, 1 ≤ i.val → i.val + 2 ≤ m →
        (∑ v, bPart B (x i) v) = 0 ∧
        (∑ v, cPart C (x i) v) = 0)

def claim_5 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ G : Fin (2 ^ (n / 7)) → SimpleGraph (Fin (7 * (n / 7))),
      (∀ i j : Fin (2 ^ (n / 7)), i ≠ j → ¬ Nonempty (SimpleGraph.Iso (G i) (G j))) ∧
      (∀ i j : Fin (2 ^ (n / 7)), Cospectral (G i) (G j))

def claim_6 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ G : Fin (2 ^ (n / 13)) → SimpleGraph (Fin (13 * (n / 13))),
      (∀ i j : Fin (2 ^ (n / 13)), i ≠ j → ¬ Nonempty (SimpleGraph.Iso (G i) (G j))) ∧
      (∀ t : ℝ, ∀ i j : Fin (2 ^ (n / 13)), CospectralAtD t (G i) (G j))

end Audit.A7281
