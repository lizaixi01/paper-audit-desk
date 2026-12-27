import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2924s9

def occurrenceCount (n : ℕ) (A : Fin n → Fin n → ℕ) (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = s)).card

noncomputable def improvedBound (n : ℕ) : ℝ :=
  (n : ℝ) - ((1 : ℝ) / 85) * Real.log (n : ℝ)

def isTransversal (n : ℕ) (A : Fin n → Fin n → ℕ)
    (T : Finset (Fin n × Fin n)) : Prop :=
  (∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → p = q) ∧
  (∀ p ∈ T, ∀ q ∈ T, p.2 = q.2 → p = q) ∧
  (∀ p ∈ T, ∀ q ∈ T, A p.1 p.2 = A q.1 q.2 → p = q)

def hasFullTransversal (n : ℕ) (A : Fin n → Fin n → ℕ) : Prop :=
  ∃ T : Finset (Fin n × Fin n), isTransversal n A T ∧ T.card = n

noncomputable def withinImprovedBound (n : ℕ) (A : Fin n → Fin n → ℕ) : Prop :=
  ∀ s : ℕ, (occurrenceCount n A s : ℝ) ≤ improvedBound n

noncomputable def isCounterexample (n : ℕ) : Prop :=
  ∃ A : Fin n → Fin n → ℕ, withinImprovedBound n A ∧ ¬ hasFullTransversal n A

noncomputable def claim_1 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ isCounterexample n

end Audit.A2924s9
