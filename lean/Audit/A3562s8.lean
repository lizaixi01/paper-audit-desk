import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s8

noncomputable def spectrumF {p n : ℕ} [Fact p.Prime]
    (a : Fin n → ZMod p) (ξ : ZMod p) : ℝ :=
  ∏ j : Fin n, Real.sqrt ((1 + Real.cos (2 * Real.pi *
    ((a j).val : ℝ) * (ξ.val : ℝ) / (p : ℝ))) / 2)

noncomputable def spectrum {p n : ℕ} [Fact p.Prime]
    (ε₂ : ℝ) (a : Fin n → ZMod p) : Set (ZMod p) :=
  {ξ | ε₂ ≤ spectrumF a ξ}

def iteratedSumset {G : Type*} [AddCommGroup G] : ℕ → Set G → Set G
  | 0, A => A
  | k + 1, A => {y | ∃ (f : Fin (k + 1) → G),
      (∀ i, f i ∈ A) ∧ (∑ i, f i) = y}

noncomputable def claim_1 : Prop :=
  ∀ (n d p k : ℕ) [Fact p.Prime]
      (ε₀ ε₁ ε₂ : ℝ) (a : Fin n → ZMod p),
    1 ≤ d → d ≤ n → 4 ≤ k →
    0 < ε₀ → 0 < ε₁ → 0 < ε₂ →
    ∃ C : ℕ, 0 < C ∧
      ((C : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℤ) - (d : ℤ)) * (p : ℝ) ≤
        ((spectrum ε₂ a).ncard : ℝ) ∧
      ((spectrum ε₂ a).ncard : ℝ) ≤
        (C : ℝ) * (2 : ℝ) ^ ((n : ℤ) - (d : ℤ)) * (p : ℝ)) ∧
      ((iteratedSumset k (spectrum ε₂ a)).ncard : ℝ) ≤
        (Nat.choose (C + k - 3) (k - 2) : ℝ) *
          (C : ℝ) * (2 : ℝ) ^ ((n : ℤ) - (d : ℤ)) * (p : ℝ)

end Audit.A3562s8
