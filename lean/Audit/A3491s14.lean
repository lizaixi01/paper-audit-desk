import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s14

noncomputable def Lfun (δ : ℝ) : ℝ :=
  2 + (Int.ceil (Real.log δ⁻¹) : ℝ)

noncomputable def normOne {G : Type} [AddCommGroup G] (B : Finset G) (f : G → ℂ) : ℝ :=
  ∑ x ∈ B, ‖f x‖

noncomputable def normInf {G : Type} [AddCommGroup G] (B : Finset G) (f : G → ℂ) : ℝ :=
  (B.image fun x => ‖f x‖).max.getD 0

noncomputable def fourier {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (p : H → G → ℂ) (B : Finset G) (f : G → ℂ) (γ : H) : ℂ :=
  ∑ x ∈ B, f x * p γ x

noncomputable def spectrum {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (p : H → G → ℂ) (B : Finset G) (f : G → ℂ) (η : ℝ) : Set H :=
  {γ : H | η * normOne B f ≤ ‖fourier p B f γ‖}

noncomputable def spectrumOfSet {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (p : H → G → ℂ) (B : Finset G) (ε : ℝ) : Set H :=
  {γ : H | ε * (B.card : ℝ) ≤ ‖∑ x ∈ B, p γ x‖}

noncomputable def altSpan {H : Type} [AddCommGroup H] (Lam : Finset H) : Set H :=
  {s : H | ∃ e : H → ℤ,
    (∀ a ∈ Lam, e a = -1 ∨ e a = 0 ∨ e a = 1) ∧
    s = ∑ a ∈ Lam, e a • a}

noncomputable def coveredBy {H : Type} [AddCommGroup H]
    (S Γ : Set H) (d : ℝ) : Prop :=
  ∃ Lam : Finset H, (Lam.card : ℝ) ≤ d ∧
    ∀ γ ∈ S, ∃ a ∈ Γ, ∃ b ∈ Γ, ∃ s ∈ altSpan Lam, γ = a - b + s

noncomputable def normOneReal {H : Type} [AddCommGroup H] [Fintype H]
    (ω : H → ℝ) : ℝ :=
  ∑ γ ∈ Finset.univ, |ω γ|

noncomputable def claim_1 : Prop :=
  ∀ (G H : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H]
    (p : H → G → ℂ),
    (∀ γ₁ γ₂ x, p (γ₁ + γ₂) x = p γ₁ x * p γ₂ x) →
    (∀ x, p 0 x = 1) →
    ∀ (B : Finset G), B.Nonempty →
    ∀ (f : G → ℂ), 0 < normOne B f →
    ∀ (η ε : ℝ), 0 < η → η ≤ 1 →
    ∀ (ω : H → ℝ), (∀ γ, 0 ≤ ω γ) →
    (∀ γ, γ ∉ spectrum p B f η → ω γ = 0) →
    0 ≤ ε →
    ε ≤ Real.exp (-8 * Lfun η *
      Lfun (normOne B f / (normInf B f * (B.card : ℝ)))) →
    ∃ Δ' : Finset H,
      (∀ γ ∈ Δ', γ ∈ spectrum p B f η) ∧
      ((2 : ℝ) ^ 12)⁻¹ * η * normOneReal ω ≤ ∑ γ ∈ Δ', ω γ ∧
      coveredBy (Δ' : Set H)
        (spectrumOfSet p B ε)
        ((2 : ℝ) ^ 14 *
          Lfun (normOne B f / (normInf B f * (B.card : ℝ))) * η⁻¹)

end Audit.A3491s14
