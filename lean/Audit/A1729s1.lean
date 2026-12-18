import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1729s1

abbrev CompleteEdge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

def edgeColor {n : ℕ} (c : CompleteEdge n → ℕ) (v w : Fin n) : ℕ :=
  if h : v < w then c ⟨(v, w), h⟩
  else if h' : w < v then c ⟨(w, v), h'⟩
  else 0

def numberOfColors {n : ℕ} (c : CompleteEdge n → ℕ) : ℕ :=
  ((Finset.univ : Finset (CompleteEdge n)).image c).card

abbrev PathEdgeIndex {k : ℕ} (p : Fin k → ℕ) :=
  Sigma (fun i : Fin k => {j : Fin (p i) // j.val + 1 < p i})

def pathEdgeColors {k : ℕ} {p : Fin k → ℕ} {n : ℕ}
    (c : CompleteEdge n → ℕ)
    (v : (Sigma (fun i : Fin k => Fin (p i))) → Fin n) : Finset ℕ :=
  (Finset.univ : Finset (PathEdgeIndex p)).image
    (fun e : PathEdgeIndex p =>
      edgeColor c
        (v ⟨e.1, e.2.1⟩)
        (v ⟨e.1, ⟨e.2.1.val + 1, e.2.2⟩⟩))

def IsRainbowLinearForestCopy {k : ℕ} (p : Fin k → ℕ) (n : ℕ)
    (c : CompleteEdge n → ℕ) : Prop :=
  ∃ v : (Sigma (fun i : Fin k => Fin (p i))) → Fin n,
    Function.Injective v ∧
      (pathEdgeColors c v).card = Fintype.card (PathEdgeIndex p)

noncomputable def arLinearForest {k : ℕ} (p : Fin k → ℕ) (n : ℕ) : ℕ :=
  sSup {m : ℕ |
    ∃ c : CompleteEdge n → ℕ,
      numberOfColors c = m ∧ ¬ IsRainbowLinearForestCopy p n c}

def totalVertices {k : ℕ} (p : Fin k → ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k)).sum (fun i => p i))

def halfVertexSum {k : ℕ} (p : Fin k → ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k)).sum (fun i => p i / 2))

def oddCount {k : ℕ} (p : Fin k → ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin k)).filter (fun i => p i % 2 = 1)).card)

def evenCount {k : ℕ} (p : Fin k → ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin k)).filter (fun i => p i % 2 = 0)).card)

def epsilon {k : ℕ} (p : Fin k → ℕ) : ℕ :=
  if oddCount p = k then 1 else 2

def sValue {k : ℕ} (p : Fin k → ℕ) : ℕ :=
  halfVertexSum p - epsilon p

def rValue {k : ℕ} (p : Fin k → ℕ) : ℕ :=
  if evenCount p = 1 then 2 else 1

def claim_1 : Prop :=
  ∀ (k : ℕ) (p : Fin k → ℕ) (n : ℕ),
    2 ≤ k →
      (∀ i : Fin k, 2 ≤ p i) →
        totalVertices p ≤ n →
          max
              (Nat.choose (totalVertices p - 2) 2 + 1)
              (sValue p * n - Nat.choose (sValue p + 1) 2 + rValue p)
            ≤ arLinearForest p n

end Audit.A1729s1
