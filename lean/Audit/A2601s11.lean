import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2601s11

def PsiB (B : ℝ) : Set ℕ := {b | (Nat.totient b : ℝ) ≤ B}
def FB (B : ℝ) : Set ℚ := {x | ∃ a b : ℕ, b ∈ PsiB B ∧ 1 ≤ a ∧ a ≤ b ∧ Nat.Coprime a b ∧ x = (a : ℚ) / (b : ℚ)}
def dN (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id
def rhoZero (a : ℕ → ℕ → ℚ) (n s : ℕ) (θ : ℚ) : ℚ :=
  -∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 k, ∑ i ∈ Finset.Icc 1 s,
    a i k / (((l : ℚ) + θ) ^ i)
def claim_1 : Prop :=
  ∃ C : ℝ, ∀ (r : ℚ) (s : ℕ) (B : ℝ) (P n : ℕ) (a : ℕ → ℕ → ℚ) (θ : ℚ),
    0 < r →
    Odd s →
    0 < s →
    0 < B →
    C < (s : ℝ) →
    C < B →
    (s : ℝ) ≥ 10 * (2 * (r : ℝ) + 1) * B ^ 2 →
    2 * r.den ∣ P →
    (∀ b : ℕ, b ∈ PsiB B → ∀ p : ℕ, p.Prime → p ∣ b → (p - 1) ∣ P) →
    P ∣ n →
    0 < n →
    θ ∈ FB B →
    ∃ z : ℤ, ((dN (n + 1) : ℚ) ^ (s + 1)) * rhoZero a n s θ = (z : ℚ)

end Audit.A2601s11
