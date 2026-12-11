import Mathlib

set_option autoImplicit false

namespace Audit.A1736s1

def matchings {n : ℕ} (d : Fin n → ℕ) : Finset ((Σ i : Fin n, Fin (d i)) ≃ (Σ i : Fin n, Fin (d i))) :=
  Finset.univ.filter fun f => (∀ a, f (f a) = a) ∧ ∀ a, f a ≠ a

def oneEdgeHalfEndpoints {n : ℕ} (d : Fin n → ℕ) (f : (Σ i : Fin n, Fin (d i)) ≃ (Σ i : Fin n, Fin (d i))) : ℕ :=
  (Finset.univ.filter fun a : Σ i : Fin n, Fin (d i) => d a.1 = 1 ∧ d (f a).1 = 1).card

noncomputable def expectedOneEdgeComponents {n : ℕ} (d : Fin n → ℕ) : ℝ :=
  (((matchings d).sum fun f => (oneEdgeHalfEndpoints d f : ℝ)) / ((matchings d).card : ℝ)) / 2

def claim_1 : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℕ) (m n1 : ℕ),
    Finset.univ.sum d = 2 * m →
    n1 = (Finset.univ.filter fun i => d i = 1).card →
    (∀ i, 0 < d i) →
    Monotone d →
    1 < m →
    expectedOneEdgeComponents d = (Nat.choose n1 2 : ℝ) / ((m : ℝ) - 1)

end Audit.A1736s1
