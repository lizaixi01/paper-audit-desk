import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2601s11

open Classical

noncomputable def psiSet (B : ℝ) : Set ℕ :=
  {b : ℕ | 0 < b ∧ (Nat.totient b : ℝ) ≤ B}

noncomputable def zeroSet (B : ℝ) : Set ℚ :=
  {θ : ℚ | ∃ a b : ℕ, b ∈ psiSet B ∧ 1 ≤ a ∧ a ≤ b ∧ Nat.Coprime a b ∧ θ = (a : ℚ) / (b : ℚ)}

noncomputable def pPeriod (B : ℝ) (r : ℚ) : ℕ :=
  2 * r.den * sInf {m : ℕ | 0 < m ∧ ∀ b ∈ psiSet B, ∀ p ∈ b.primeFactors, (p - 1) ∣ m}

noncomputable def a1PowN (B : ℝ) (r : ℚ) (n : ℕ) : ℚ :=
  ∏ᶠ b : ℕ, if b ∈ psiSet B then (b : ℚ) ^ ((n / r.den) * (2 * r.num.natAbs + r.den) * Nat.totient b) else 1

noncomputable def a2PowN (B : ℝ) (r : ℚ) (n : ℕ) : ℚ :=
  ∏ᶠ b : ℕ, if b ∈ psiSet B then
    ∏ p ∈ b.primeFactors, (p : ℚ) ^ ((n / (r.den * (p - 1))) * (2 * r.num.natAbs + r.den) * Nat.totient b)
  else 1

noncomputable def auxR (B : ℝ) (r : ℚ) (s n : ℕ) (t : ℚ) : ℚ :=
  a1PowN B r n * a2PowN B r n *
    ((Nat.factorial n : ℚ) ^ (s + 1) /
      ((Nat.factorial (n / r.den) : ℚ) ^ ((2 * r.num.natAbs + r.den) * Nat.card (zeroSet B)))) *
    (((t - r * (n : ℚ)) *
      ∏ᶠ θ : ℚ, if θ ∈ zeroSet B then
        ∏ j ∈ Finset.range ((n / r.den) * (2 * r.num.natAbs + r.den)),
          (t - r * (n : ℚ) + (j : ℚ) + θ)
      else 1) /
      ∏ j ∈ Finset.range (n + 1), (t + (j : ℚ)) ^ (s + 1))

def dLcm (m : ℕ) : ℕ :=
  (Finset.Icc 1 m).lcm id

noncomputable def rhoZero (n s : ℕ) (a : ℕ → ℕ → ℚ) (θ : ℚ) : ℚ :=
  - ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.Icc 1 s,
      a i k / ((l : ℚ) + θ) ^ i

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (r : ℚ), 0 < r →
    ∀ (s : ℕ), 0 < s → Odd s → (C < (s : ℝ)) →
    ∀ (B : ℝ), (C < B) → ((10 : ℝ) * (2 * (r : ℝ) + 1) * B ^ 2 ≤ (s : ℝ)) →
    ∀ (n : ℕ), 0 < n → pPeriod B r ∣ n →
    ∀ (a : ℕ → ℕ → ℚ),
      (∀ t : ℚ, (∀ j ≤ n, t + (j : ℚ) ≠ 0) →
        auxR B r s n t =
          ∑ i ∈ Finset.Icc 1 s, ∑ k ∈ Finset.range (n + 1), a i k / (t + (k : ℚ)) ^ i) →
      ∀ θ ∈ zeroSet B,
        ∃ z : ℤ, (z : ℚ) = ((dLcm (n + 1) : ℚ) ^ (s + 1)) * rhoZero n s a θ

end Audit.A2601s11
