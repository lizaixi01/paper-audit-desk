import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2670s7

def tensorInner {I₁ I₂ I₃ : ℕ}
    (X Y : Fin I₁ → Fin I₂ → Fin I₃ → ℝ) : ℝ :=
  ∑ i : Fin I₁, ∑ j : Fin I₂, ∑ k : Fin I₃, X i j k * Y i j k

def tensorFrobSq {I₁ I₂ I₃ : ℕ}
    (X : Fin I₁ → Fin I₂ → Fin I₃ → ℝ) : ℝ :=
  tensorInner X X

def tensorAdd {I₁ I₂ I₃ : ℕ}
    (X Y : Fin I₁ → Fin I₂ → Fin I₃ → ℝ) : Fin I₁ → Fin I₂ → Fin I₃ → ℝ :=
  fun i j k => X i j k + Y i j k

def tensorSub {I₁ I₂ I₃ : ℕ}
    (X Y : Fin I₁ → Fin I₂ → Fin I₃ → ℝ) : Fin I₁ → Fin I₂ → Fin I₃ → ℝ :=
  fun i j k => X i j k - Y i j k

def tensorSmul {I₁ I₂ I₃ : ℕ} (c : ℝ)
    (X : Fin I₁ → Fin I₂ → Fin I₃ → ℝ) : Fin I₁ → Fin I₂ → Fin I₃ → ℝ :=
  fun i j k => c * X i j k

def mode1Mul {r₁ I₁ I₂ I₃ : ℕ}
    (X : Fin r₁ → Fin I₂ → Fin I₃ → ℝ)
    (U : Matrix (Fin I₁) (Fin r₁) ℝ) : Fin I₁ → Fin I₂ → Fin I₃ → ℝ :=
  fun i₁ i₂ i₃ => ∑ j : Fin r₁, X j i₂ i₃ * U i₁ j

def mode2Mul {I₁ r₂ I₂ I₃ : ℕ}
    (X : Fin I₁ → Fin r₂ → Fin I₃ → ℝ)
    (U : Matrix (Fin I₂) (Fin r₂) ℝ) : Fin I₁ → Fin I₂ → Fin I₃ → ℝ :=
  fun i₁ i₂ i₃ => ∑ j : Fin r₂, X i₁ j i₃ * U i₂ j

def mode3Mul {I₁ I₂ r₃ I₃ : ℕ}
    (X : Fin I₁ → Fin I₂ → Fin r₃ → ℝ)
    (U : Matrix (Fin I₃) (Fin r₃) ℝ) : Fin I₁ → Fin I₂ → Fin I₃ → ℝ :=
  fun i₁ i₂ i₃ => ∑ j : Fin r₃, X i₁ i₂ j * U i₃ j

def tuckerProd {r₁ r₂ r₃ I₁ I₂ I₃ : ℕ}
    (C : Fin r₁ → Fin r₂ → Fin r₃ → ℝ)
    (U₁ : Matrix (Fin I₁) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin I₂) (Fin r₂) ℝ)
    (U₃ : Matrix (Fin I₃) (Fin r₃) ℝ) : Fin I₁ → Fin I₂ → Fin I₃ → ℝ :=
  mode3Mul (mode2Mul (mode1Mul C U₁) U₂) U₃

def claim_1 : Prop :=
  ∀ (I₁ I₂ I₃ r₁ r₂ r₃ : ℕ)
    (Y S Z Γ₁ Γ₂ : Fin I₁ → Fin I₂ → Fin I₃ → ℝ)
    (μ : ℝ) (_ : μ ≠ 0)
    (C₀ : Fin r₁ → Fin r₂ → Fin r₃ → ℝ)
    (U₁₀ : Matrix (Fin I₁) (Fin r₁) ℝ)
    (U₂₀ : Matrix (Fin I₂) (Fin r₂) ℝ)
    (U₃₀ : Matrix (Fin I₃) (Fin r₃) ℝ),
    let objOrig (X : Fin I₁ → Fin I₂ → Fin I₃ → ℝ) : ℝ :=
      tensorInner Γ₁ (tensorSub (tensorSub Y X) S) +
      tensorInner Γ₂ (tensorSub X Z) +
      (μ / 2) * (tensorFrobSq (tensorSub (tensorSub Y X) S) +
                 tensorFrobSq (tensorSub X Z))
    let objEquiv (X : Fin I₁ → Fin I₂ → Fin I₃ → ℝ) : ℝ :=
      μ * tensorFrobSq
        (tensorSub X
          (tensorSmul (1 / 2 : ℝ)
            (tensorAdd (tensorAdd (tensorSub Y S) Z)
              (tensorSmul (1 / μ) (tensorSub Γ₁ Γ₂)))))
    (U₁₀.transpose * U₁₀ = 1 ∧ U₂₀.transpose * U₂₀ = 1 ∧ U₃₀.transpose * U₃₀ = 1) →
    ((∀ (C : Fin r₁ → Fin r₂ → Fin r₃ → ℝ)
        (U₁ : Matrix (Fin I₁) (Fin r₁) ℝ)
        (U₂ : Matrix (Fin I₂) (Fin r₂) ℝ)
        (U₃ : Matrix (Fin I₃) (Fin r₃) ℝ),
        U₁.transpose * U₁ = 1 ∧ U₂.transpose * U₂ = 1 ∧ U₃.transpose * U₃ = 1 →
        objOrig (tuckerProd C₀ U₁₀ U₂₀ U₃₀) ≤ objOrig (tuckerProd C U₁ U₂ U₃))
     ↔
     (∀ (C : Fin r₁ → Fin r₂ → Fin r₃ → ℝ)
        (U₁ : Matrix (Fin I₁) (Fin r₁) ℝ)
        (U₂ : Matrix (Fin I₂) (Fin r₂) ℝ)
        (U₃ : Matrix (Fin I₃) (Fin r₃) ℝ),
        U₁.transpose * U₁ = 1 ∧ U₂.transpose * U₂ = 1 ∧ U₃.transpose * U₃ = 1 →
        objEquiv (tuckerProd C₀ U₁₀ U₂₀ U₃₀) ≤ objEquiv (tuckerProd C U₁ U₂ U₃)))

end Audit.A2670s7
