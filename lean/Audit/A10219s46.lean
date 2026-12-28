import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s46

def canonicalMatrix (n : ℕ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => if a = i then if b = j then (1 : ℝ) else 0 else 0

def matrixInner (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (Matrix.transpose X * Y)

def generalFeasible (n : ℕ) (M X : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ Ω,
    matrixInner n (canonicalMatrix n p.1 p.2) X =
      matrixInner n (canonicalMatrix n p.1 p.2) M

def entryFeasible (n : ℕ) (M X : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ Ω, X p.1 p.2 = M p.1 p.2

def generalRankMinimizer (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Finset (Fin n × Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  generalFeasible n M X Ω ∧
    ∀ Y : Matrix (Fin n) (Fin n) ℝ,
      generalFeasible n M Y Ω → Matrix.rank X ≤ Matrix.rank Y

def entryRankMinimizer (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Finset (Fin n × Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  entryFeasible n M X Ω ∧
    ∀ Y : Matrix (Fin n) (Fin n) ℝ,
      entryFeasible n M Y Ω → Matrix.rank X ≤ Matrix.rank Y

def claim_1 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Finset (Fin n × Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ),
    generalRankMinimizer n M Ω X ↔ entryRankMinimizer n M Ω X

end Audit.A10219s46
