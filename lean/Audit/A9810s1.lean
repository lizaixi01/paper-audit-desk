import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9810s1

open Finset

def crossData {n : ℕ} (t q : ℕ) (k : ℕ → ℕ)
    (F : ℕ → Finset (Finset (Fin n))) : Prop :=
  (∀ i ∈ Icc 1 t, (F i).Nonempty ∧ ∀ a ∈ F i, a.card = k i) ∧
  ∀ i ∈ Icc 1 t, ∀ j ∈ Icc 1 t, i ≠ j →
    ∀ a ∈ F i, ∀ b ∈ F j, q ≤ (a ∩ b).card

def C (n k : ℕ) : ℤ := (n.choose k : ℤ)

def sizes (t : ℕ) (k : ℕ → ℕ) : Prop :=
  ∀ i ∈ Icc 1 t, ∀ j ∈ Icc 1 t, i ≤ j → k j ≤ k i

def p43 : Prop :=
  ∀ (n t : ℕ) (k : ℕ → ℕ) (F : ℕ → Finset (Finset (Fin n))),
    2 ≤ t → sizes t k → 0 < k t → k 1 + k 2 ≤ n → crossData t 1 k F →
    (∑ i ∈ Icc 1 t, ((F i).card : ℤ)) ≤
      max (C n (k 1) - C (n - k t) (k 1) +
        ∑ i ∈ Icc 2 t, C (n - k t) (k i - k t))
        (∑ i ∈ Icc 1 t, C (n - 1) (k i - 1))

def p44 : Prop :=
  ∀ (n t k q : ℕ) (F : ℕ → Finset (Finset (Fin n))),
    2 ≤ t → 1 ≤ q → q < k → 2*k - q < n → crossData t q (fun _ => k) F →
    (∑ i ∈ Icc 1 t, ((F i).card : ℤ)) ≤
      max (C n k - (∑ i ∈ range q, C k i * C (n-k) (k-i)) + t - 1)
        ((t : ℤ) * C (n-q) (k-q))

def p45 : Prop :=
  ∀ (n t q : ℕ) (k : ℕ → ℕ) (F : ℕ → Finset (Finset (Fin n))),
    2 ≤ t → sizes t k → 1 ≤ q → q < k t → k 1 + k 2 - q < n →
    crossData t q k F →
    (∑ i ∈ Icc 1 t, ((F i).card : ℤ)) ≤
      max (C n (k 1) - (∑ i ∈ range q, C (k t) i * C (n-k t) (k 1-i)) +
        ∑ i ∈ Icc 2 t, C (n-k t) (k i-k t))
        (∑ i ∈ Icc 1 t, C (n-q) (k i-q))

def claim_1 : Prop := p45 → p44 ∧ p43

end Audit.A9810s1
