import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s13

def inMagogDomain (k n : ℕ) (a : Fin k → ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧
  (∀ h : 0 < k, a ⟨0, h⟩ ≤ n + 1) ∧
  (∀ i : ℕ, ∀ hi : i + 1 < k, a ⟨i + 1, hi⟩ ≤ a ⟨i, Nat.lt_of_succ_lt hi⟩ + 1)

def satisfiesXConditions (X : (k : ℕ) → (n : ℕ) → (Fin k → ℕ) → ℤ) : Prop :=
  (∀ k n a, 1 ≤ k → k < n →
    (∀ h : 0 < k, a ⟨0, h⟩ ≤ n) →
    (∀ i : ℕ, ∀ hi : i + 1 < k, a ⟨i + 1, hi⟩ ≤ a ⟨i, Nat.lt_of_succ_lt hi⟩) →
    (∀ i : Fin k, 1 ≤ a i) →
    (∑ S : Finset (Fin k), (-1 : ℤ) ^ S.card * X k n (fun i => if i ∈ S then a i - 1 else a i)) =
      X k (n - 1) a) ∧
  (∀ k n a, inMagogDomain k n a →
    ∀ i : ℕ, ∀ hi : i + 1 < k,
      a ⟨i + 1, hi⟩ = a ⟨i, Nat.lt_of_succ_lt hi⟩ + 1 → X k n a = 0) ∧
  (∀ k n a (hk : 0 < k), inMagogDomain k n a →
    a ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 0 → X k n a = 0) ∧
  (∀ k n a (hk : 0 < k), inMagogDomain k n a →
    a ⟨0, hk⟩ = n + 1 → X k n a = 0) ∧
  (∀ k a (hk : 2 ≤ k), inMagogDomain k k a →
    X k k a =
      X (k - 1) k (fun i => a ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le k 1)⟩) *
        (if a ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hk) Nat.one_pos⟩ = 1 then 1 else 0)) ∧
  (∀ a : Fin 1 → ℕ, inMagogDomain 1 1 a →
    X 1 1 a = (if 1 = a ⟨0, Nat.one_pos⟩ then 1 else 0))

def claim_1 : Prop :=
  ∃ X : (k : ℕ) → (n : ℕ) → (Fin k → ℕ) → ℤ,
    satisfiesXConditions X ∧
    ∀ Y : (k : ℕ) → (n : ℕ) → (Fin k → ℕ) → ℤ,
      satisfiesXConditions Y →
      ∀ k n a, inMagogDomain k n a → Y k n a = X k n a

end Audit.A3004s13
