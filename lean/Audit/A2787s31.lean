import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2787s31

noncomputable def denumerant (k : ℕ) (A : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.card {x : Fin k → ℕ // ∑ i : Fin k, x i * A i.val = n}

noncomputable def weightedPowerSum (k p μ : ℕ) (A : ℕ → ℕ) (lam : ℂ) : ℂ :=
  ∑' n : ℕ, if denumerant k A n ≤ p then lam ^ n * (n : ℂ) ^ μ else 0

def claim_1 : Prop :=
  ∀ (k p μ : ℕ) (A : ℕ → ℕ) (lam : ℂ) (m : ℕ → ℕ) (ell : ℕ → ℤ),
    2 ≤ k →
    (∀ i : ℕ, i < k → 0 < A i) →
    (∀ i : ℕ, i < k → A 0 ≤ A i) →
    (∀ d : ℕ, (∀ i : ℕ, i < k → d ∣ A i) → d = 1) →
    lam ≠ 0 →
    lam ^ (A 0) ≠ 1 →
    (∀ i : ℕ, i < A 0 →
      m i % A 0 = i ∧
      p < denumerant k A (m i) ∧
      ¬ (0 ≤ (m i : ℤ) - (A 0 : ℤ) ∧
        p < denumerant k A (((m i : ℤ) - (A 0 : ℤ)).toNat))) →
    (∀ i : ℕ, 1 ≤ i → i < A 0 → ell i = ((m i : ℤ) - (i : ℤ)) / (A 0 : ℤ)) →
    ell 0 = ((m 0 : ℤ) - (A 0 : ℤ)) / (A 0 : ℤ) →
    weightedPowerSum k p μ A lam =
      (∑ i ∈ Finset.Icc 1 (A 0 - 1),
        ∑ j ∈ Finset.Icc (1 : ℤ) (ell i),
          lam ^ (((m i : ℤ) - j * (A 0 : ℤ)).toNat) *
            (((m i : ℤ) - j * (A 0 : ℤ) : ℤ) : ℂ) ^ μ) +
      ∑ j ∈ Finset.Icc (1 : ℤ) (ell 0),
        lam ^ (((m 0 : ℤ) - j * (A 0 : ℤ)).toNat) *
          (((m 0 : ℤ) - j * (A 0 : ℤ) : ℤ) : ℂ) ^ μ

end Audit.A2787s31
