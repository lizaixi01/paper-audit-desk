import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2601s7

open BigOperators

/-- Hurwitz zeta value ζ(i, α) = Σ_{m=0}^∞ 1/(m+α)^i, as in the paper. -/
noncomputable def hurwitzZetaR (i : ℕ) (α : ℝ) : ℝ :=
  ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + α) ^ i

/-- The Denominator Set Ψ_B = { b ∈ ℕ | φ(b) ≤ B }. -/
noncomputable def PsiB (B : ℝ) : ℕ → Prop := fun b => (Nat.totient b : ℝ) ≤ B

/-- The Zero Set F_B. -/
noncomputable def FB (B : ℝ) : Set ℚ :=
  { x : ℚ | ∃ b : ℕ, PsiB B b ∧ ∃ a : ℕ, 1 ≤ a ∧ a ≤ b ∧ Nat.Coprime a b ∧ x = (a : ℚ) / (b : ℚ) }

/-- R_n(t) = Σ_{i=1}^s Σ_{k=0}^n a_{i,k}/(t+k)^i, and r_{n,θ} = Σ_{m=1}^∞ R_n(m+θ). -/
noncomputable def rnTheta (a : ℕ → ℕ → ℝ) (s n : ℕ) (θ : ℝ) : ℝ :=
  ∑' m : ℕ, ∑ i ∈ Finset.Icc 1 s, ∑ k ∈ Finset.Icc 0 n,
    a i k / (((m : ℝ) + 1 + θ + (k : ℝ)) ^ i)

/-- ρ_i = Σ_{k=0}^n a_{i,k}. -/
noncomputable def rhoI (a : ℕ → ℕ → ℝ) (n i : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 0 n, a i k

/-- ρ_{0,θ} = - Σ_{k=0}^n Σ_{ℓ=0}^k Σ_{i=1}^s a_{i,k}/(ℓ+θ)^i. -/
noncomputable def rhoZero (a : ℕ → ℕ → ℝ) (s n : ℕ) (θ : ℝ) : ℝ :=
  -∑ k ∈ Finset.Icc 0 n, ∑ ℓ ∈ Finset.Icc 0 k, ∑ i ∈ Finset.Icc 1 s,
    a i k / (((ℓ : ℝ) + θ) ^ i)

noncomputable def claim_1 : Prop :=
  ∀ (s : ℕ), Odd s → 3 ≤ s →
  ∀ (B : ℝ), 1 ≤ B →
  ∀ (n : ℕ), ∀ (a : ℕ → ℕ → ℝ),
    (∀ i k, a i k ∈ Set.range ((↑) : ℚ → ℝ)) →
    (∑ k ∈ Finset.Icc 0 n, a 1 k) = 0 →
    ∀ θ ∈ FB B,
      rnTheta a s n (θ : ℝ) =
        rhoZero a s n (θ : ℝ) +
          ∑ i ∈ (Finset.Icc 3 s).filter (fun i => i % 2 = 1),
            rhoI a n i * hurwitzZetaR i (θ : ℝ)

end Audit.A2601s7
