import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s2

noncomputable def euclidInner {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, u i * v i

def isOriginLine (d : ℕ) (L : Submodule ℝ (Fin d → ℝ)) : Prop :=
  ∃ v : Fin d → ℝ, v ≠ 0 ∧ L = Submodule.span ℝ ({v} : Set (Fin d → ℝ))

def linePairAngle {d : ℕ} (L₁ L₂ : Submodule ℝ (Fin d → ℝ)) (θ : ℝ) : Prop :=
  ∃ u₁ ∈ L₁, ∃ u₂ ∈ L₂,
    euclidInner u₁ u₁ = 1 ∧ euclidInner u₂ u₂ = 1 ∧
      Real.arccos |euclidInner u₁ u₂| = θ

noncomputable def N (α : ℝ) (d : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ S : Finset (Submodule ℝ (Fin d → ℝ)),
    S.card = n ∧
    (∀ L ∈ S, isOriginLine d L) ∧
    (∀ L₁ ∈ S, ∀ L₂ ∈ S, L₁ ≠ L₂ → linePairAngle L₁ L₂ (Real.arccos α))}

def claim_1 : Prop :=
  ∀ k : ℤ, k ≥ 2 →
    ∃ d₀ : ℕ, ∀ d : ℕ, d > d₀ →
      (N (1 / (2 * (k : ℝ) - 1)) d : ℤ) =
        Int.floor (((k : ℝ) * ((d : ℝ) - 1)) / ((k : ℝ) - 1))

end Audit.A3522s2
