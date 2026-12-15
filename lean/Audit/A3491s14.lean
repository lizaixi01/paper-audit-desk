import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s14

noncomputable def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G]
    (ev : G → (AddChar G ℂ) → ℂ)
    (hγ0 : ∀ γ : AddChar G ℂ, ev 0 γ = 1)
    (hγadd : ∀ (x y : G) (γ : AddChar G ℂ), ev (x + y) γ = ev x γ * ev y γ)
    (hx0 : ∀ x : G, ev x 0 = 1)
    (hxadd : ∀ (x : G) (γ δ : AddChar G ℂ), ev x (γ + δ) = ev x γ * ev x δ)
    (hxneg : ∀ (x : G) (γ : AddChar G ℂ), ev x (-γ) = (ev x γ)⁻¹)
    (horth : ∀ γ : AddChar G ℂ, γ ≠ 0 → ∑ x : G, ev x γ = 0)
    (B : Finset G) (f : G → ℂ) (hf : ∀ x, x ∉ B → f x = 0)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hB : 0 < (B.card : ℝ))
    (hfsup : 0 < ∑ x : G, ‖f x‖)
    (ω : AddChar G ℂ → ℝ) (hω : ∀ γ, 0 ≤ ω γ)
    (hωsupp : ∀ γ, ω γ ≠ 0 →
      η * (∑ x : G, ‖f x‖) ≤ ‖∑ x : G, f x * ev x γ‖)
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ Real.exp
      (-8 * (2 + ⌈Real.log (1 / η)⌉₊)
        * (2 + ⌈Real.log (1 / ((∑ x : G, ‖f x‖) /
          ((⨆ x : G, ‖f x‖) * (B.card : ℝ))))⌉₊))),
    ∃ (Δ' Λ : Finset (AddChar G ℂ)),
      (∀ γ ∈ Δ', η * (∑ x : G, ‖f x‖) ≤ ‖∑ x : G, f x * ev x γ‖) ∧
      (Λ.card : ℝ) ≤ (2 ^ 14 : ℝ) *
        (2 + ⌈Real.log (1 / ((∑ x : G, ‖f x‖) /
          ((⨆ x : G, ‖f x‖) * (B.card : ℝ))))⌉₊) / η ∧
      ∑ γ ∈ Δ', ω γ ≥ (2 : ℝ) ^ (-12 : ℝ) * η * ∑ γ : AddChar G ℂ, ω γ ∧
      ∀ γ ∈ Δ', ∃ a b : AddChar G ℂ,
        ε * (B.card : ℝ) ≤ ‖∑ x ∈ B, ev x a‖ ∧
        ε * (B.card : ℝ) ≤ ‖∑ x ∈ B, ev x b‖ ∧
        ∃ e : AddChar G ℂ → ℤ, (∀ lam, e lam ∈ ({-1, 0, 1} : Set ℤ)) ∧
          (∀ lam, lam ∉ Λ → e lam = 0) ∧
          γ = a - b + ∑ lam ∈ Λ, e lam • lam

end Audit.A3491s14
