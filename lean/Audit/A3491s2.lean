import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s2

noncomputable def lpNormC {α : Type} [Fintype α] (f : α → ℂ) (p : ℝ) : ℝ :=
  Real.rpow (∑ x, Real.rpow ‖f x‖ p) (1 / p)

noncomputable def lpNormR {α : Type} [Fintype α] (f : α → ℝ) (p : ℝ) : ℝ :=
  Real.rpow (∑ x, Real.rpow ‖f x‖ p) (1 / p)

noncomputable def fourierOf {G : Type} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (γ : AddChar G ℂ) : ℂ :=
  ∑ x, f x * γ x

noncomputable def spectrumOf {G : Type} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (η : ℝ) : Set (AddChar G ℂ) :=
  {γ | η * lpNormC f 1 ≤ ‖fourierOf f γ‖}

noncomputable def energyOf {G : Type} [AddCommGroup G] [Fintype G]
    [Fintype (AddChar G ℂ)] (ω : AddChar G ℂ → ℝ)
    (Γ : Set (AddChar G ℂ)) (m : ℕ) : ℝ :=
  ∑ γ₁ : Fin m → AddChar G ℂ, ∑ γ₂ : Fin m → AddChar G ℂ,
    (∏ i, ω (γ₁ i)) * (∏ j, ω (γ₂ j)) *
      Γ.indicator (fun _ => (1 : ℝ)) ((∑ i, γ₁ i) - (∑ j, γ₂ j))

def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [Fintype (AddChar G ℂ)],
    ∀ ε : ℝ, ε ∈ Set.Icc (0 : ℝ) 1 →
    ∀ B : Finset G,
    ∀ η : ℝ, η ∈ Set.Icc (0 : ℝ) 1 →
    ∀ f : B → ℂ,
    ∀ ω : AddChar G ℂ → ℝ, (∀ γ, 0 ≤ ω γ) →
    ∀ m : ℕ, 1 ≤ m →
      energyOf ω
          (spectrumOf ((B : Set G).indicator (fun _ => (1 : ℂ))) ε) m ≥
        (lpNormR ω 1) ^ (2 * m) *
          ((η * lpNormC f 1 /
              (lpNormC f ((2 * (m : ℝ)) / ((2 * (m : ℝ)) - 1)) *
                Real.rpow (B.card : ℝ) (1 / (2 * (m : ℝ))))) ^ (2 * m) - ε)

end Audit.A3491s2
