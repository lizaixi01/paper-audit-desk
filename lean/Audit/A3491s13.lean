import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s13

noncomputable def weightL1 (Ĝ : Type*) [Fintype Ĝ] (ω : Ĝ → ℝ) : ℝ :=
  ∑ γ : Ĝ, ω γ

noncomputable def weightL2 (Ĝ : Type*) [Fintype Ĝ] (ω : Ĝ → ℝ) : ℝ :=
  Real.sqrt (∑ γ : Ĝ, (ω γ) ^ 2)

noncomputable def spectrumEnergy (Ĝ : Type*) [AddCommGroup Ĝ] [Fintype Ĝ]
    (m : ℕ) (ω : Ĝ → ℝ) (Γ : Set Ĝ) : ℝ := by
  classical
  exact ∑ v₁ : Fin m → Ĝ, ∑ v₂ : Fin m → Ĝ,
    (∏ i : Fin m, ω (v₁ i)) * (∏ j : Fin m, ω (v₂ j)) *
      (if (∑ i : Fin m, v₁ i) - (∑ j : Fin m, v₂ j) ∈ Γ then 1 else 0)

noncomputable def coveredBy (Ĝ : Type*) [AddCommGroup Ĝ]
    (S : Set Ĝ) (Γ : Set Ĝ) (d : ℕ) : Prop := by
  classical
  exact ∃ Λ : Finset Ĝ, Λ.card ≤ d ∧
    S ⊆ {z : Ĝ | ∃ a ∈ Γ, ∃ b ∈ Γ,
      ∃ ε : Λ → ℤ,
        (∀ i : Λ, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) ∧
        z = (a - b) + ∑ i : Λ, (ε i) • (i.1 : Ĝ)}

noncomputable def claim_1 : Prop :=
  ∀ (Ĝ : Type*) [AddCommGroup Ĝ] [Fintype Ĝ]
    (Γ : Set Ĝ) (ω : Ĝ → ℝ),
    (∀ γ : Ĝ, 0 ≤ ω γ) →
    (∀ γ : Ĝ, -γ ∈ Γ ↔ γ ∈ Γ) →
    ∀ (m d n : ℕ),
      2 ≤ m → 2 ≤ n → n ≤ d → 4 * m ≤ d →
      weightL2 Ĝ ω ≤ Real.sqrt (m : ℝ) * (d : ℝ)⁻¹ * weightL1 Ĝ ω →
      (∃ Δ : Finset Ĝ,
        ((n : ℝ) / (d : ℝ)) * weightL1 Ĝ ω ≤ ∑ γ ∈ Δ, ω γ ∧
        coveredBy Ĝ (Δ : Set Ĝ) Γ (2 * d)) ∨
      spectrumEnergy Ĝ m ω Γ ≤
        (2 : ℝ) ^ (13 * m + 6 * n) *
          (m : ℝ) ^ (2 * m) * (d : ℝ) ^ (-(2 * m : ℤ)) *
          (weightL1 Ĝ ω) ^ (2 * m)

end Audit.A3491s13
