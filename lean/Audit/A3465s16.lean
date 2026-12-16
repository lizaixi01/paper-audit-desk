import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s16

noncomputable def betaParam (k : ℕ) (ξ : ℝ) : ℝ :=
  ξ / (20 * (k + 2 : ℝ) ^ 2)

noncomputable def mTwoVal (k : ℕ) (ξ ε : ℝ) (m : ℕ) : ℝ :=
  (1 / (k + 2 : ℝ) - betaParam k ξ - Real.sqrt ε) * (m : ℝ)

noncomputable def redCoeff (k : ℕ) (ξ ε : ℝ) : ℝ :=
  (k + 1 + 0.5 * ξ) / (k + 2 : ℝ) - Real.sqrt ε

noncomputable def rhsFun (k : ℕ) (ξ ε : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  redCoeff k ξ ε * x * (m : ℝ) - x * (x - 1) / 2

def claim_1 : Prop :=
  ∀ (k s m M : ℕ) (ξ δ ε η : ℝ) (eFB : ℕ) (degFB : ℕ → ℕ),
    3 ≤ k →
    0 < ξ →
    ξ < 1 / 10 →
    0 < δ →
    δ < (10 : ℝ) ^ (-15 : ℤ) →
    δ < ξ ^ 2 / (600 * (k + 2 : ℝ) ^ 2) →
    0 < η →
    0 < ε →
    ε < η →
    ε < (betaParam k ξ) ^ 2 →
    ε < 1 →
    ⌈1 / ε⌉₊ ≤ m →
    m ≤ M →
    2 * s ≤ m →
    mTwoVal k ξ ε m ≤ ((2 * s : ℕ) : ℝ) →
    (∀ i ∈ Finset.range (2 * s), redCoeff k ξ ε * (m : ℝ) ≤ (degFB i : ℝ)) →
    (eFB : ℝ) ≥ (∑ i ∈ Finset.range (2 * s), (degFB i : ℝ)) - (((2 * s).choose 2 : ℕ) : ℝ) ∧
    (∑ i ∈ Finset.range (2 * s), (degFB i : ℝ)) - (((2 * s).choose 2 : ℕ) : ℝ) ≥
      redCoeff k ξ ε * ((2 * s : ℕ) : ℝ) * (m : ℝ) - (((2 * s).choose 2 : ℕ) : ℝ) ∧
    ((2 * s).choose 2 : ℕ) = 2 * s * (2 * s - 1) / 2 →
    (∀ (d₁ d₂ s₁ s₂ : ℕ), d₁ = 2 * s₁ → d₂ = 2 * s₂ → d₁ ≤ m → d₂ ≤ m →
      mTwoVal k ξ ε m ≤ (d₁ : ℝ) → (d₁ : ℝ) ≤ (d₂ : ℝ) →
      rhsFun k ξ ε m (d₁ : ℝ) ≤ rhsFun k ξ ε m (d₂ : ℝ)) ∧
    rhsFun k ξ ε m (mTwoVal k ξ ε m) ≤ rhsFun k ξ ε m ((2 * s : ℕ) : ℝ) ∧
    rhsFun k ξ ε m ((2 * s : ℕ) : ℝ) ≤ (eFB : ℝ)

end Audit.A3465s16
