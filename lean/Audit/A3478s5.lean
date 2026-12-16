import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s5

noncomputable def efun (α : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I)

noncomputable def primeSet (eps : ℝ) (H : ℕ) : Finset ℕ :=
  Finset.filter
    (fun p => p.Prime ∧ (eps ^ 2 / 2) * (H : ℝ) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ eps ^ 2 * (H : ℝ))
    (Finset.range (Nat.ceil (eps ^ 2 * (H : ℝ)) + 1))

noncomputable def coeffCP (g₁ g₂ : ℕ → ℂ) (p : ℕ) : ℂ :=
  (starRingEnd ℂ (g₁ p)) * (starRingEnd ℂ (g₂ p))

noncomputable def sumSH (eps : ℝ) (H : ℕ) (g₁ g₂ : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ p ∈ primeSet eps H, (coeffCP g₁ g₂ p) / (p : ℂ) * efun (α * (p : ℝ))

noncomputable def xiSet (a H : ℕ) (b h : ℤ) (eps : ℝ) (g₁ g₂ : ℕ → ℂ) :
    Finset ℕ := by
  classical
  exact Finset.filter
    (fun ξ => ∃ η ∈ Finset.range a,
      eps ^ 2 / Real.log (H : ℝ) ≤
        ‖sumSH eps H g₁ g₂
          (-(((b + h : ℝ) * (η : ℝ)) / (a : ℝ) +
            (h : ℝ) * (ξ : ℝ) / (H : ℝ)))‖)
    (Finset.range H)

noncomputable def leftSum (a H : ℕ) (b h : ℤ) (eps : ℝ)
    (g₁ g₂ x₁ x₂ : ℕ → ℂ) : ℂ :=
  ∑ p ∈ primeSet eps H,
    (coeffCP g₁ g₂ p) / (p : ℂ) *
      ∑ j ∈ Finset.filter
        (fun j : ℕ => (1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧
          (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
          ((j : ℤ) : ZMod a) = (((p : ℤ) * b : ℤ) : ZMod a))
        (Finset.Icc (1 : ℕ) H),
        x₁ j * x₂ ((j : ℤ) + (p : ℤ) * h).toNat

def claim_1 : Prop :=
  ∀ (a : ℕ) (h : ℤ), 1 ≤ a → h ≠ 0 →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b : ℤ) (eps : ℝ) (H : ℕ) (g₁ g₂ x₁ x₂ : ℕ → ℂ),
        0 < eps → 1 < H → a ∣ H →
        (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → g₁ (m * n) = g₁ m * g₁ n) →
        (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → g₂ (m * n) = g₂ m * g₂ n) →
        (∀ n : ℕ, n ≠ 0 → ‖g₁ n‖ = 1) →
        (∀ n : ℕ, n ≠ 0 → ‖g₂ n‖ = 1) →
        (∀ j ∈ Finset.Icc (1 : ℕ) H, ‖x₁ j‖ ≤ 1 ∧ ‖x₂ j‖ ≤ 1) →
        ‖leftSum a H b h eps g₁ g₂ x₁ x₂‖ ≤
          C * ((H : ℝ) / Real.log (H : ℝ)) *
            (eps ^ 2 +
              ∑ ξ ∈ xiSet a H b h eps g₁ g₂,
                (1 / (H : ℝ)) *
                  ‖∑ j ∈ Finset.Icc (1 : ℕ) H,
                    x₁ j * efun (-(j : ℝ) * (ξ : ℝ) / (H : ℝ))‖)

end Audit.A3478s5
