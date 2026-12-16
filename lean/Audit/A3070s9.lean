import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3070s9

open Classical

noncomputable def psiReal (K : Type) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] (x : K) : ℝ :=
  if Algebra.trace (ZMod 2) K x = 0 then 1 else -1

noncomputable def gaussPeriod (K : Type) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] (N i : ℕ) (α : Kˣ) : ℝ :=
  ∑ t ∈ Finset.range (orderOf (α ^ N)),
    psiReal K (((α ^ i * (α ^ N) ^ t : Kˣ) : K))

noncomputable def codewordOf (K : Type) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] (n₁ n₂ : ℕ) (g₁ g₂ : Kˣ) (a b c : K) :
    Fin (n₁ * n₂) → ZMod 2 :=
  fun i => Algebra.trace (ZMod 2) K
    (a * (((g₁ ^ i.val : Kˣ) : K)) + b * (((g₂ ^ i.val : Kˣ) : K)) + c)

noncomputable def hammingWeight {L : ℕ} (v : Fin L → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

noncomputable def weightFrequency (K : Type) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] (n₁ n₂ : ℕ) (g₁ g₂ : Kˣ) (w : ℝ) : ℕ :=
  Nat.card {v : Fin (n₁ * n₂) → ZMod 2 //
    (∃ a b c : K, v = codewordOf K n₁ n₂ g₁ g₂ a b c) ∧
      (hammingWeight v : ℝ) = w}

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 2) K]
    (m n₁ n₂ N₁ N₂ : ℕ) (α g₁ g₂ : Kˣ),
    0 < m →
    0 < n₁ →
    0 < n₂ →
    0 < N₁ →
    0 < N₂ →
    Fintype.card K = 2 ^ m →
    orderOf α = 2 ^ m - 1 →
    g₁ = α ^ N₁ →
    g₂ = α ^ N₂ →
    orderOf g₁ = n₁ →
    orderOf g₂ = n₂ →
    2 ^ m - 1 = n₁ * N₁ →
    2 ^ m - 1 = n₂ * N₂ →
    Nat.Coprime n₁ n₂ →
    N₁ ∣ (2 ^ m - 1) / (2 - 1) →
    N₂ ∣ (2 ^ m - 1) / (2 - 1) →
    weightFrequency K n₁ n₂ g₁ g₂ 0 = 1 ∧
    weightFrequency K n₁ n₂ g₁ g₂ (n₁ * n₂ : ℝ) = 1 ∧
    (∀ k : ℕ, k < N₂ →
      weightFrequency K n₁ n₂ g₁ g₂
        ((n₁ * n₂ : ℝ) / 2 - (n₁ : ℝ) / 2 * gaussPeriod K N₂ k α)
        = (2 ^ m - 1) / N₂) ∧
    (∀ k : ℕ, k < N₂ →
      weightFrequency K n₁ n₂ g₁ g₂
        ((n₁ * n₂ : ℝ) / 2 + (n₁ : ℝ) / 2 * gaussPeriod K N₂ k α)
        = (2 ^ m - 1) / N₂) ∧
    (∀ j : ℕ, j < N₁ →
      weightFrequency K n₁ n₂ g₁ g₂
        ((n₁ * n₂ : ℝ) / 2 - (n₂ : ℝ) / 2 * gaussPeriod K N₁ j α)
        = (2 ^ m - 1) / N₁) ∧
    (∀ j : ℕ, j < N₁ →
      weightFrequency K n₁ n₂ g₁ g₂
        ((n₁ * n₂ : ℝ) / 2 + (n₂ : ℝ) / 2 * gaussPeriod K N₁ j α)
        = (2 ^ m - 1) / N₁) ∧
    (∀ j k : ℕ, j < N₁ → k < N₂ →
      weightFrequency K n₁ n₂ g₁ g₂
        ((n₁ * n₂ : ℝ) / 2 - (1 : ℝ) / 2 * gaussPeriod K N₁ j α * gaussPeriod K N₂ k α)
        = (2 ^ m - 1) / N₂) ∧
    (∀ j k : ℕ, j < N₁ → k < N₂ →
      weightFrequency K n₁ n₂ g₁ g₂
        ((n₁ * n₂ : ℝ) / 2 + (1 : ℝ) / 2 * gaussPeriod K N₁ j α * gaussPeriod K N₂ k α)
        = (2 ^ m - 1) / N₂)

end Audit.A3070s9
