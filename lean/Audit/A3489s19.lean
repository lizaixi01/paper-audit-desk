import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s19

def Ck (N : ℕ) (S : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (N - k), S i * S (i + k)

def energy (N : ℕ) (S : ℕ → ℤ) : ℤ :=
  ∑ k ∈ Finset.Ico 1 N, (Ck N S k) ^ 2

def complementSeq (S : ℕ → ℤ) : ℕ → ℤ :=
  fun i => - S i

def reverseSeq (N : ℕ) (S : ℕ → ℤ) : ℕ → ℤ :=
  fun i => S (N - 1 - i)

def alternateComplementSeq (S : ℕ → ℤ) : ℕ → ℤ :=
  fun i => ((-1 : ℤ) ^ i) * S i

def claim_1 : Prop :=
  ∀ (N : ℕ) (S : ℕ → ℤ),
    (∀ i : ℕ, i < N → S i = 1 ∨ S i = -1) →
    (∀ k : ℕ, k < N → Ck N (complementSeq S) k = Ck N S k) ∧
    (∀ k : ℕ, k < N → Ck N (reverseSeq N S) k = Ck N S k) ∧
    (∀ k : ℕ, k < N →
      (Even k → Ck N (alternateComplementSeq S) k = Ck N S k) ∧
      (Odd k → Ck N (alternateComplementSeq S) k = - Ck N S k)) ∧
    energy N (complementSeq S) = energy N S ∧
    energy N (reverseSeq N S) = energy N S ∧
    energy N (alternateComplementSeq S) = energy N S

end Audit.A3489s19
