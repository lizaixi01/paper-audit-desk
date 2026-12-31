import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s52

open scoped BigOperators

def gram (m n : ℕ) (v : Fin m → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ α : Fin m, v α i * v α j

def connectivityDynamics (m n : ℕ) (τ : ℝ) (s : Fin m → ℝ)
    (a b : ℝ → Fin m → Fin n → ℝ) : Prop :=
  (∀ (t : ℝ) (α : Fin m) (i : Fin n),
    deriv (fun u : ℝ => a u α i) t =
      ((s α - ∑ j : Fin n, a t α j * b t α j) * b t α i
        - ∑ γ : Fin m, if γ = α then (0 : ℝ) else
            b t γ i * ∑ j : Fin n, a t α j * b t γ j) / τ) ∧
  (∀ (t : ℝ) (α : Fin m) (i : Fin n),
    deriv (fun u : ℝ => b u α i) t =
      ((s α - ∑ j : Fin n, a t α j * b t α j) * a t α i
        - ∑ γ : Fin m, if γ = α then (0 : ℝ) else
            a t γ i * ∑ j : Fin n, b t α j * a t γ j) / τ)

def MatrixRiccatti (n : ℕ) (x : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ A B C D : Matrix (Fin n) (Fin n) ℝ,
    ∀ (t : ℝ) (i j : Fin n),
      deriv (fun u : ℝ => x u i j) t =
        (A + B * x t + x t * C + x t * D * x t) i j

def riccattiEquivalent (m n : ℕ) (τ : ℝ) (s : Fin m → ℝ)
    (a0 b0 : Fin m → Fin n → ℝ) : Prop :=
  gram m n a0 = gram m n b0 →
    ∀ (a b : ℝ → Fin m → Fin n → ℝ),
      a 0 = a0 → b 0 = b0 →
      connectivityDynamics m n τ s a b →
      MatrixRiccatti n (fun t => gram m n (a t))

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (τ : ℝ), 0 < τ →
      ∀ (s : Fin m → ℝ) (a0 b0 : Fin m → Fin n → ℝ),
        riccattiEquivalent m n τ s a0 b0

end Audit.A10265s52
