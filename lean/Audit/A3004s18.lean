import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s18

def nextA (k : ℕ) (a : Fin k → ℤ) (i : Fin k) : ℤ :=
  if h : i.val + 1 < k then a ⟨i.val + 1, h⟩ else 0

def activeSet (k : ℕ) (a : Fin k → ℤ) : Finset (Fin k) :=
  Finset.univ.filter fun i => 0 < a i - nextA k a i

def decrAt (k : ℕ) (a : Fin k → ℤ) (S : Finset (Fin k)) : Fin k → ℤ :=
  fun i => a i - (if i ∈ S then (1 : ℤ) else (0 : ℤ))

def minShifted (k : ℕ) (a : Fin k → ℤ) : Fin k → ℤ :=
  fun i =>
    if h : i.val = 0 then a i
    else min (a ⟨i.val - 1, by have hi := i.isLt; omega⟩ - 1) (a i)

def landGog (k : ℕ) (n : ℕ) (a : Fin k → ℤ) : Prop :=
  k ≤ n ∧
  (∀ i : Fin k, a i ≤ (n : ℤ)) ∧
  (∀ i j : Fin k, i ≤ j → a j ≤ a i) ∧
  (∀ i : Fin k, (1 : ℤ) ≤ a i) ∧
  (∀ i : Fin k, (k : ℤ) - (i.val : ℤ) ≤ a i)

def overlineLandGog (k : ℕ) (n : ℕ) (a : Fin k → ℤ) : Prop :=
  k ≤ n ∧
  (∀ i : Fin k, a i ≤ (n : ℤ) + 1) ∧
  (∀ i j : Fin k, i ≤ j → a j ≤ a i) ∧
  (∀ i : Fin k, (k : ℤ) - 1 - (i.val : ℤ) ≤ a i) ∧
  (∀ i j : Fin k, i.val = 0 → j.val = 1 → a i = (n : ℤ) + 1 → a j ≤ (n : ℤ)) ∧
  (∀ i j : Fin k, i.val = 0 → j.val = 1 → (n : ℤ) = (k : ℤ) →
    a i = (k : ℤ) → a j < (k : ℤ))

def gogSystem (Y : (k : ℕ) → ℕ → (Fin k → ℤ) → ℤ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, ∀ a : Fin k → ℤ, k < n → landGog k n a →
    (∑ S ∈ (activeSet k a).powerset,
      (-1 : ℤ) ^ S.card * Y k n (decrAt k a S)) =
    Y k (n - 1) (minShifted k a)) ∧
  (∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, ∀ a : Fin k → ℤ, overlineLandGog k n a →
    (∃ i : Fin k, a i = (k : ℤ) - 1 - (i.val : ℤ)) → Y k n a = 0) ∧
  (∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, ∀ a : Fin k → ℤ, overlineLandGog k n a →
    (∀ i : Fin k, i.val = 0 → a i = (n : ℤ) + 1) → Y k n a = 0) ∧
  (∀ k' : ℕ, ∀ a : Fin (k' + 1) → ℤ,
    overlineLandGog (k' + 1) (k' + 1) a →
    (∀ i : Fin (k' + 1), i.val = 0 → a i = ((k' + 1 : ℕ) : ℤ)) →
    Y (k' + 1) (k' + 1) a = Y k' (k' + 1) (Fin.tail a)) ∧
  (Y 1 1 (fun _ => (1 : ℤ)) = 1)

def claim_1 : Prop :=
  ∃ Y : (k : ℕ) → ℕ → (Fin k → ℤ) → ℤ,
    gogSystem Y ∧
    ∀ Y' : (k : ℕ) → ℕ → (Fin k → ℤ) → ℤ, gogSystem Y' →
      ∀ k : ℕ, ∀ n : ℕ, ∀ a : Fin k → ℤ,
        overlineLandGog k n a → Y k n a = Y' k n a

end Audit.A3004s18
