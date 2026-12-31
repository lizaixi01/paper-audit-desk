import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s44

def realDot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

def col {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) : Fin n → ℝ :=
  fun i => X i j

def labelShape {n K : ℕ} (y : Fin n → Fin K → Option ℝ) : Prop :=
  ∀ i j, y i j = none ∨ y i j = some (1 : ℝ) ∨ y i j = some (-1 : ℝ)

def seenAt {n K : ℕ} (y : Fin n → Fin K → Option ℝ) (i : Fin n) (j : Fin K) : Prop :=
  ∃ v : ℝ, y i j = some v

def multiclassFeasible {n K : ℕ}
    (f : Fin n → Fin n → ℝ)
    (y : Fin n → Fin K → Option ℝ)
    (X : Matrix (Fin n) (Fin K) ℝ) : Prop :=
  ∀ (i : Fin n) (j : Fin K) (v : ℝ),
    y i j = some v → realDot (f i) (col X j) = v

def observationFeasible {n K : ℕ}
    (f : Fin n → Fin n → ℝ)
    (y : Fin n → Fin K → Option ℝ)
    (X : Matrix (Fin n) (Fin K) ℝ) : Prop :=
  ∀ (i : Fin n) (j : Fin K),
    seenAt y i j → ∃ v : ℝ, y i j = some v ∧ realDot (f i) (col X j) = v

def IsLeastRank {n K : ℕ}
    (F : Matrix (Fin n) (Fin K) ℝ → Prop)
    (X : Matrix (Fin n) (Fin K) ℝ) : Prop :=
  F X ∧ ∀ Y : Matrix (Fin n) (Fin K) ℝ, F Y → Matrix.rank X ≤ Matrix.rank Y

def lowRank {n K : ℕ} (X : Matrix (Fin n) (Fin K) ℝ) : Prop :=
  Matrix.rank X < K

def claim_1 : Prop :=
  ∀ (n K : ℕ), 0 < n → 0 < K →
  ∀ (f : Fin n → Fin n → ℝ)
    (y : Fin n → Fin K → Option ℝ),
    labelShape y →
    ∀ W : Matrix (Fin n) (Fin K) ℝ,
      lowRank W →
      multiclassFeasible f y W →
      (∀ X : Matrix (Fin n) (Fin K) ℝ,
        IsLeastRank (multiclassFeasible f y) X ↔
          IsLeastRank (observationFeasible f y) X) ∧
      ∃ X : Matrix (Fin n) (Fin K) ℝ,
        IsLeastRank (multiclassFeasible f y) X ∧
          Matrix.rank X ≤ Matrix.rank W

end Audit.A10219s44
