import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2601s7

def PsiB (B : ℝ) : Set ℕ := {b | (Nat.totient b : ℝ) ≤ B}

def FBset (B : ℝ) : Set ℚ := {q | ∃ a b : ℕ, b ∈ PsiB B ∧ 1 ≤ a ∧ a ≤ b ∧ Nat.Coprime a b ∧ q = (a : ℚ) / (b : ℚ)}

noncomputable def hurwitzVal (i : ℕ) (α : ℝ) : ℝ := ∑' m : ℕ, (((m : ℝ) + α) ^ i)⁻¹

def rhoVal (a : ℕ → ℕ → ℚ) (n i : ℕ) : ℚ := ∑ k ∈ Finset.range (n + 1), a i k

def rho0Val (a : ℕ → ℕ → ℚ) (n s : ℕ) (θ : ℚ) : ℚ :=
  - ∑ k ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (k + 1), ∑ i ∈ Finset.Icc 1 s, a i k / (((ℓ : ℚ) + θ) ^ i)

noncomputable def rThetaVal (R : ℝ → ℝ) (θ : ℚ) : ℝ := ∑' m : ℕ, R (((m : ℝ) + 1) + (θ : ℝ))

def claim_1 : Prop :=
  ∀ (s : ℕ) (B : ℝ) (r : ℚ) (n : ℕ) (θ : ℚ) (a : ℕ → ℕ → ℚ) (R : ℝ → ℝ),
    0 < s →
    Odd s →
    0 < B →
    0 < r →
    10 * (2 * (r : ℝ) + 1) * B ^ 2 ≤ (s : ℝ) →
    0 < n →
    θ ∈ FBset B →
    (∀ t : ℝ, (∀ k : ℕ, k ≤ n → t + (k : ℝ) ≠ 0) →
      R t = ∑ i ∈ Finset.Icc 1 s, ∑ k ∈ Finset.range (n + 1), (a i k : ℝ) / ((t + (k : ℝ)) ^ i)) →
    rThetaVal R θ =
      (rho0Val a n s θ : ℝ) +
        ∑ i ∈ Finset.filter (fun i => i % 2 = 1) (Finset.Icc 3 s),
          (rhoVal a n i : ℝ) * hurwitzVal i (θ : ℝ)

end Audit.A2601s7
