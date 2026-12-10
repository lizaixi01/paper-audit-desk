import Mathlib

set_option autoImplicit false

namespace Audit.A1650

/-- Auxiliary predicate: the indexed congruence classes cover all polynomials over K. -/
def CoversAll (K : Type*) [Field K] (n : ℕ)
    (a d : Fin n → Polynomial K) : Prop :=
  ∀ f : Polynomial K, ∃ i : Fin n, d i ∣ f - a i

/-- Auxiliary predicate: every modulus value occurs exactly s times at most, and s is attained. -/
def MultEq (K : Type*) [Field K] (n : ℕ) (d : Fin n → Polynomial K) (s : ℕ) : Prop :=
  (∀ e : Polynomial K, Nat.card {i : Fin n // d i = e} ≤ s) ∧
    ∃ e : Polynomial K, Nat.card {i : Fin n // d i = e} = s

/-- Theorem 1.4: a covering system of fixed multiplicity has a modulus of bounded degree. -/
def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (K : Type*) [Field K] [Fintype K], 2 ≤ Nat.card K →
    ∀ (s n : ℕ) (a d : Fin n → Polynomial K), 1 ≤ s →
    (∀ i, (d i).Monic) → (∀ i, 1 ≤ (d i).natDegree) →
    MultEq K n d s → CoversAll K n a d →
    ∃ i : Fin n, ((d i).natDegree : ℝ) ≤
        3 * (c + 3 * Real.logb (Nat.card K : ℝ) (s : ℝ)) *
          Real.log (c * (s : ℝ) + 3 * (s : ℝ) * Real.logb (Nat.card K : ℝ) (s : ℝ)) ∧
      ∀ j : Fin n, (d i).natDegree ≤ (d j).natDegree

end Audit.A1650
