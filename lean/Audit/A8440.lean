import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8440

open scoped Topology

/-- The coefficient a(p^k) in Theorem 1.9 (Brudern, 2008) of arXiv 1603.08453. -/
noncomputable def brudernA (ρ : ℕ → ℝ) (p k : ℕ) : ℝ :=
  ρ (p ^ k) / (p : ℝ) ^ k - ρ (p ^ (k - 1)) / (p : ℝ) ^ (k - 1)

/-- The local factor at the prime power p^m exactly dividing n, in Theorem 1.9. -/
noncomputable def brudernFactor (ρA ρB : ℕ → ℝ) (p m : ℕ) : ℝ :=
  1 + ∑ k ∈ Finset.Icc 1 m, (p : ℝ) ^ (k - 1) * brudernA ρA p k * brudernA ρB p k / ((p : ℝ) - 1)
    - (p : ℝ) ^ m * brudernA ρA p (m + 1) * brudernA ρB p (m + 1) / ((p : ℝ) - 1) ^ 2

/-- The singular series sigma(n) of Theorem 1.9, as a product over all primes p,
with m the exact exponent of p in n (including m = 0 for p not dividing n). -/
noncomputable def brudernSigma (ρA ρB : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏' p : ℕ, if p.Prime then brudernFactor ρA ρB p (padicValNat p n) else 1

open Classical in
/-- The sequence whose limit defines rho_A(d) in Section 1.6 of the paper:
the sum of the indicator of A over the multiples k * d, for k up to x / d. -/
noncomputable def densSeq (A : Set ℕ) (d : ℕ) (x : ℝ) : ℝ :=
  (d / x) * ∑ k ∈ Finset.Icc 1 ⌊x / d⌋₊, Set.indicator A (fun _ => (1 : ℝ)) (k * d)

open Classical in
/-- The representation count r(n) of Theorem 1.9, counted over a in [1, n-1]
with b = n - a, which is the same count as over pairs (a, b) with a + b = n. -/
noncomputable def repCount (A B : Set ℕ) (n : ℕ) : ℕ :=
  ∑ a ∈ Finset.Icc 1 (n - 1), Set.indicator A (fun _ => 1) a * Set.indicator B (fun _ => 1) (n - a)

/-- Theorem 1.9 (Brudern, 2008) of arXiv 1603.08453. A and B are sequences of
positive integers whose characteristic functions are multiplicative, rhoA and
rhoB are their density functions, given by their defining limits. -/
def claim_1 : Prop :=
  ∀ A B : Set ℕ, ∀ ρA ρB : ℕ → ℝ,
    (1 ∈ A) → (0 ∉ A) →
    (∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → (m * n ∈ A ↔ m ∈ A ∧ n ∈ A)) →
    (1 ∈ B) → (0 ∉ B) →
    (∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → (m * n ∈ B ↔ m ∈ B ∧ n ∈ B)) →
    (∀ d : ℕ, 0 < d → Filter.Tendsto (densSeq A d) Filter.atTop (𝓝 (ρA d))) →
    (∀ d : ℕ, 0 < d → Filter.Tendsto (densSeq B d) Filter.atTop (𝓝 (ρB d))) →
    0 < ρA 1 → 0 < ρB 1 →
    Filter.Tendsto (fun n : ℕ => ((repCount A B n : ℝ) - ρA 1 * ρB 1 * brudernSigma ρA ρB n * n) / n)
      Filter.atTop (𝓝 0)

end Audit.A8440
