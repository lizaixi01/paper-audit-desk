import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2787s31

noncomputable def denumerant {k : ℕ} (A : Fin k → ℕ) (n : ℕ) : ℕ :=
  Nat.card {x : Fin k → ℕ // ∑ i, x i * A i = n}

noncomputable def weightedPowerSum {k : ℕ} (A : Fin k → ℕ) (p μ : ℕ)
    (lam : ℂ) : ℂ :=
  ∑' n : {n : ℕ // denumerant A n ≤ p}, lam ^ n.val * (n.val : ℂ) ^ μ

def ellPos (a : ℕ) (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  (m i - i) / a

def ellZero (a : ℕ) (m : ℕ → ℕ) : ℕ :=
  (m 0 - a) / a

def claim_1 : Prop :=
  ∀ (k : ℕ) (A : Fin k → ℕ) (a p μ : ℕ) (lam : ℂ) (m : ℕ → ℕ),
    2 ≤ k →
    (∀ i : Fin k, 0 < A i) →
    Finset.univ.gcd A = 1 →
    (∀ i : Fin k, a ≤ A i) →
    (∃ i : Fin k, A i = a) →
    lam ≠ 1 →
    lam ≠ 0 →
    lam ^ a ≠ 1 →
    (∀ i : ℕ, i < a → m i % a = i) →
    (∀ i : ℕ, i < a → p < denumerant A (m i)) →
    (∀ i : ℕ, i < a → ∀ n : ℕ, m i = n + a → denumerant A n ≤ p) →
    weightedPowerSum A p μ lam =
      (∑ i ∈ Finset.Icc 1 (a - 1),
        ∑ j ∈ Finset.Icc 1 (ellPos a m i),
          lam ^ (m i - j * a) * ((m i - j * a : ℕ) : ℂ) ^ μ) +
      ∑ j ∈ Finset.Icc 1 (ellZero a m),
        lam ^ (m 0 - j * a) * ((m 0 - j * a : ℕ) : ℂ) ^ μ

end Audit.A2787s31
