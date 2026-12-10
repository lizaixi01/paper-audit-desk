import Mathlib

set_option autoImplicit false

namespace Audit.A1648

/-- Auxiliary predicate: weighing matrix of order n and weight 9 over the integers. -/
def IsW9 (n : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧ W * Matrix.transpose W = (9 : ℤ) • 1

/-- Auxiliary predicate: unbiased pair of weight 9 matrices, via the integer form with factor 3. -/
def Unb9 (n : ℕ) (W₁ W₂ : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ U : Matrix (Fin n) (Fin n) ℤ, IsW9 n U ∧ W₁ * Matrix.transpose W₂ = (3 : ℤ) • U

/-- Auxiliary predicate: pairwise unbiased finite set of weight 9 matrices. -/
def MutUnb9 (n : ℕ) (S : Finset (Matrix (Fin n) (Fin n) ℤ)) : Prop :=
  ∀ W₁ ∈ S, ∀ W₂ ∈ S, W₁ ≠ W₂ → Unb9 n W₁ W₂

/-- Auxiliary predicate: there is a pairwise unbiased set of the given card. -/
def HasSet9 (n m : ℕ) : Prop :=
  ∃ S : Finset (Matrix (Fin n) (Fin n) ℤ), S.card = m ∧ MutUnb9 n S

/-- Auxiliary predicate: maximal size equals m, expanded as existence plus next-size nonexistence. -/
def Max9 (n m : ℕ) : Prop := HasSet9 n m ∧ ¬ HasSet9 n (m + 1)

/-- Auxiliary predicate: maximal size lies in the interval from a to b, expanded likewise. -/
def Range9 (n a b : ℕ) : Prop := HasSet9 n a ∧ ¬ HasSet9 n (b + 1)

/-- Auxiliary predicate: an unbiased pair of weight 9 matrices of order n exists. -/
def Pair9 (n : ℕ) : Prop :=
  ∃ W₁ W₂ : Matrix (Fin n) (Fin n) ℤ, IsW9 n W₁ ∧ IsW9 n W₂ ∧ Unb9 n W₁ W₂

/-- Proposition 6.1: no unbiased mate at orders 10, 12, 14. -/
def claim_1 : Prop := ¬ Pair9 10 ∧ ¬ Pair9 12 ∧ ¬ Pair9 14

/-- Proposition 6.2: a pair at order 13 exists; no weighing matrix at small orders or 11. -/
def claim_2 : Prop :=
  Pair9 13 ∧ ∀ n : ℕ, 1 ≤ n → (n ≤ 9 ∨ n = 11) → ¬ ∃ W : Matrix (Fin n) (Fin n) ℤ, IsW9 n W

/-- Corollary 6.3: smallest order of an unbiased pair of weight 9 is 13. -/
def claim_3 : Prop :=
  Pair9 13 ∧ ∀ n : ℕ, 1 ≤ n → n < 13 → ¬ Pair9 n

/-- Proposition 6.4: maximal size at order 13 is 3. -/
def claim_4 : Prop := Max9 13 3

/-- Proposition 6.5: maximal size at order 15 is 7. -/
def claim_5 : Prop := Max9 15 7

/-- Proposition 6.6: maximal size at order 16 is 15. -/
def claim_6 : Prop := Max9 16 15

/-- Proposition 6.9: range of maximal sizes at orders 17 and 18. -/
def claim_7 : Prop := Range9 17 5 18 ∧ Range9 18 4 21

/-- Proposition 6.11: range of maximal size at order 19. -/
def claim_8 : Prop := Range9 19 6 27

/-- Proposition 6.12: range of maximal size at order 20. -/
def claim_9 : Prop := Range9 20 4 34

/-- Proposition 6.13: ranges of maximal sizes at orders 21 to 24. -/
def claim_10 : Prop :=
  Range9 21 3 45 ∧ Range9 22 2 63 ∧ Range9 23 9 99 ∧ Range9 24 6 96

/-- Proposition 4.3 specialized to weight 9: upper bounds for the size of an unbiased set. -/
def claim_11 : Prop :=
  ∀ (n f : ℕ) (S : Finset (Matrix (Fin n) (Fin n) ℤ)), S.card = f → MutUnb9 n S →
    (f : ℚ) ≤ (((n : ℚ) - 1) * ((n : ℚ) + 4)) / 6 ∧
    (0 < (27 : ℚ) - ((n : ℚ) + 2) →
      (f : ℚ) ≤ 9 * ((n : ℚ) - 1) / ((27 : ℚ) - ((n : ℚ) + 2)))

end Audit.A1648
