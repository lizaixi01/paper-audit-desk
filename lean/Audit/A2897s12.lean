import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s12

def indegOf {n : ℕ} (A : Finset (Fin n × Fin n)) (x : Fin n) : ℕ :=
  (A.filter fun p => p.2 = x).card

def outdegOf {n : ℕ} (A : Finset (Fin n × Fin n)) (x : Fin n) : ℕ :=
  (A.filter fun p => p.1 = x).card

def claim_1 : Prop :=
  ∀ (n l : ℕ) (VM : Finset (Fin n)) (A : Finset (Fin n × Fin n)),
    2 ≤ n →
    Even n →
    l = n / 2 - 1 →
    VM.card = 2 * l →
    (VM.filter fun x => (l : ℤ) - 1 ≤ (indegOf A x : ℤ)).card ≤ l →
    (∀ x : Fin n, x ∉ VM → (indegOf A x : ℤ) ≤ (l : ℤ) - 1) →
    (∀ x : Fin n, x ∈ VM → (indegOf A x : ℤ) ≤ (l : ℤ)) →
    (∀ x : Fin n, x ∈ VM → l ≤ outdegOf A x) →
    (A.card : ℤ) ≤ (l : ℤ) ^ 2 + (l : ℤ) * ((l : ℤ) - 2) + 2 * ((l : ℤ) - 1) ∧
      (l : ℤ) ^ 2 + (l : ℤ) * ((l : ℤ) - 2) + 2 * ((l : ℤ) - 1) < 2 * (l : ℤ) ^ 2 ∧
      2 * (l : ℤ) ^ 2 ≤ (A.card : ℤ)

end Audit.A2897s12
