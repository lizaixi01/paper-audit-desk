import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471s4

noncomputable def Hphi (φ : ℝ → ℝ) (η : ℝ) : ℝ :=
  ⨅ α : ℝ, η * φ α + (1 - η) * φ (-α)

noncomputable def Hminus (φ : ℝ → ℝ) (η : ℝ) : ℝ :=
  ⨅ α : {α : ℝ | α * (2 * η - 1) ≤ 0}, η * φ (α : ℝ) + (1 - η) * φ (-(α : ℝ))

noncomputable def psitilde (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  Hminus φ ((1 + θ) / 2) - Hphi φ ((1 + θ) / 2)

noncomputable def psi (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  sSup {c : ℝ | ∃ a b : ℝ,
    (∀ t ∈ Set.Icc (0 : ℝ) 1, a * t + b ≤ psitilde φ t) ∧ c = a * θ + b}

noncomputable def natErr {d : ℕ} (𝒳 : Set (Fin d → ℝ))
    (μ : MeasureTheory.Measure (↥𝒳 × ℤ)) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (μ {p : ↥𝒳 × ℤ | f (p.1 : Fin d → ℝ) * (p.2 : ℝ) ≤ 0}).toReal

noncomputable def robErr {d : ℕ} (𝒳 : Set (Fin d → ℝ))
    (μ : MeasureTheory.Measure (↥𝒳 × ℤ)) (f : (Fin d → ℝ) → ℝ) (ε : ℝ) : ℝ :=
  (μ {p : ↥𝒳 × ℤ | ∃ x' : ↥𝒳,
      ‖((x' : Fin d → ℝ) - (p.1 : Fin d → ℝ))‖ ≤ ε ∧
      f (x' : Fin d → ℝ) * (p.2 : ℝ) ≤ 0}).toReal

noncomputable def natStar {d : ℕ} (𝒳 : Set (Fin d → ℝ))
    (μ : MeasureTheory.Measure (↥𝒳 × ℤ)) : ℝ :=
  ⨅ g : {g : (Fin d → ℝ) → ℝ // Measurable g}, natErr 𝒳 μ g.1

noncomputable def phiRisk {d : ℕ} (𝒳 : Set (Fin d → ℝ))
    (μ : MeasureTheory.Measure (↥𝒳 × ℤ)) (φ : ℝ → ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ p, φ (f (p.1 : Fin d → ℝ) * (p.2 : ℝ)) ∂μ

noncomputable def phiStar {d : ℕ} (𝒳 : Set (Fin d → ℝ))
    (μ : MeasureTheory.Measure (↥𝒳 × ℤ)) (φ : ℝ → ℝ) : ℝ :=
  ⨅ g : {g : (Fin d → ℝ) → ℝ // Measurable g}, phiRisk 𝒳 μ φ g.1

noncomputable def bndTerm {d : ℕ} (𝒳 : Set (Fin d → ℝ))
    (μ : MeasureTheory.Measure (↥𝒳 × ℤ)) (φ : ℝ → ℝ) (ε : ℝ) (lam : ℝ)
    (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ p, ⨆ x' : {x' : ↥𝒳 | ‖((x' : Fin d → ℝ) - (p.1 : Fin d → ℝ))‖ ≤ ε},
    φ (f (x' : Fin d → ℝ) * f (p.1 : Fin d → ℝ) / lam) ∂μ

noncomputable def claim_1 : Prop :=
  ∀ (φ : ℝ → ℝ),
    (∀ x, 0 ≤ φ x) →
    (∀ η, η ∈ Set.Icc (0 : ℝ) 1 → η ≠ 1 / 2 → Hminus φ η > Hphi φ η) →
    Filter.Tendsto φ Filter.atTop (nhds (0 : ℝ)) →
    ∀ ξ > 0, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    ∀ (d : ℕ), ∀ 𝒳 : Set (Fin d → ℝ), 2 ≤ Nat.card ↥𝒳 →
    ∀ ε : ℝ, 0 < ε →
    ∃ (μ : MeasureTheory.Measure (↥𝒳 × ℤ)) (f : (Fin d → ℝ) → ℝ) (lam : ℝ),
      MeasureTheory.IsProbabilityMeasure μ ∧
      μ {p : ↥𝒳 × ℤ | p.2 = 1 ∨ p.2 = -1} = 1 ∧
      0 < lam ∧
      robErr 𝒳 μ f ε - natStar 𝒳 μ = θ ∧
      psi φ (θ - bndTerm 𝒳 μ φ ε lam f) ≤ phiRisk 𝒳 μ φ f - phiStar 𝒳 μ φ ∧
      phiRisk 𝒳 μ φ f - phiStar 𝒳 μ φ ≤
        psi φ (θ - bndTerm 𝒳 μ φ ε lam f) + ξ

end Audit.A3471s4
