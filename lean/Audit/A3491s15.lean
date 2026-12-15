import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s15

def fourierIndicator {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (γ : AddChar G ℂ) : ℂ :=
  ∑ x : G, if x ∈ A then γ x else 0

def spectrumSet {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (η : ℝ) : Set (AddChar G ℂ) :=
  {γ : AddChar G ℂ | η * (A.card : ℝ) ≤ ‖fourierIndicator A γ‖}

def isCovered {G : Type} [AddCommGroup G] (DeltaPrime : Set (AddChar G ℂ)) (d : ℕ) : Prop :=
  ∃ Lam : Finset (AddChar G ℂ), Lam.card ≤ d ∧
    ∀ γ ∈ DeltaPrime, ∃ e : AddChar G ℂ → ℤ,
      (∀ lam ∈ Lam, e lam = -1 ∨ e lam = 0 ∨ e lam = 1) ∧
      γ = ∏ lam ∈ Lam, lam ^ e lam

def claim_1 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G) (η : ℝ),
      0 < η → η ≤ 1 → A.Nonempty →
      ∃ DeltaPrime : Set (AddChar G ℂ), ∃ d : ℕ,
        DeltaPrime ⊆ spectrumSet A η ∧
        c * η * (Set.ncard (spectrumSet A η) : ℝ) ≤ (Set.ncard DeltaPrime : ℝ) ∧
        isCovered DeltaPrime d ∧
        (d : ℝ) ≤ C * η⁻¹ * Real.log (1 / ((A.card : ℝ) / (Fintype.card G : ℝ)))

end Audit.A3491s15
