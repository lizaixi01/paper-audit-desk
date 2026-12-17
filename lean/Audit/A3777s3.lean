import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3777s3

-- The row and column labels are shifted from [m] and [n] to Fin m and Fin n.
def bipC4Free {m n : ℕ} (E₁ : Finset (Fin m × Fin n)) : Prop :=
  ¬ ∃ (i k : Fin m) (j l : Fin n),
    i ≠ k ∧ j ≠ l ∧
    (i, j) ∈ E₁ ∧ (i, l) ∈ E₁ ∧ (k, j) ∈ E₁ ∧ (k, l) ∈ E₁

def bipOccupied {m n : ℕ} (E₁ : Finset (Fin m × Fin n))
    (E₂ : Finset ((Fin m × Fin n) × (Fin m × Fin n))) (c : Fin m × Fin n) : Prop :=
  c ∈ E₁ ∨ ∃ e ∈ E₂, e.1 = c ∨ e.2 = c

def limitedC4Free {m n : ℕ} (E₁ : Finset (Fin m × Fin n))
    (E₂ : Finset ((Fin m × Fin n) × (Fin m × Fin n))) : Prop :=
  -- Condition 1 and the requirement that E₁ attains the classical maximum.
  bipC4Free E₁ ∧
  (∀ F : Finset (Fin m × Fin n), bipC4Free F → F.card ≤ E₁.card) ∧
  -- Simplicity also prevents counting a pair again in reverse order.
  (∀ e ∈ E₂, e.1 ≠ e.2 ∧ e.1 ∉ E₁ ∧ e.2 ∉ E₁) ∧
  (∀ e ∈ E₂, ∀ f ∈ E₂, e ≠ f →
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ∧
  -- Condition 2 applies only to nondegenerate pairs.
  (¬ ∃ (i p : Fin m) (j q : Fin n),
    ((i, j), (p, q)) ∈ E₂ ∧ i ≠ p ∧ j ≠ q ∧
    bipOccupied E₁ E₂ (i, q) ∧ bipOccupied E₁ E₂ (p, j)) ∧
  -- Condition 3 applies even to degenerate pairs. For a nondegenerate pair
  -- the row and column exclusions force the five cells to be distinct.
  (¬ ∃ (i p k : Fin m) (j q l : Fin n),
    ((i, j), (p, q)) ∈ E₂ ∧ k ≠ i ∧ k ≠ p ∧ l ≠ j ∧ l ≠ q ∧
    bipOccupied E₁ E₂ (k, l) ∧ bipOccupied E₁ E₂ (k, j) ∧
    bipOccupied E₁ E₂ (k, q) ∧ bipOccupied E₁ E₂ (i, l) ∧
    bipOccupied E₁ E₂ (p, l))

def limitedEdgeCount (m n t : ℕ) : Prop :=
  ∃ (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset ((Fin m × Fin n) × (Fin m × Fin n))),
    limitedC4Free E₁ E₂ ∧ E₁.card + E₂.card = t

-- Equality to the maximum requires both attainment and an upper bound.
def limitedMaximum (m n t : ℕ) : Prop :=
  limitedEdgeCount m n t ∧ ∀ s : ℕ, limitedEdgeCount m n s → s ≤ t

-- Theorem 3.1
def claim_1 : Prop :=
  (∀ m : ℕ, 2 ≤ m → limitedMaximum m 2 (m + 1)) ∧
  limitedMaximum 3 3 6 ∧
  limitedMaximum 4 3 8

end Audit.A3777s3
