import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s7

noncomputable def Lsh (δ : ℝ) : ℝ := 2 + (⌈Real.log δ⁻¹⌉ : ℝ)

noncomputable def fourier {G H : Type*} [Fintype G] (ev : H → G → ℂ) (f : G → ℂ) (γ : H) : ℂ :=
  ∑ x, f x * ev γ x

noncomputable def l1real {G : Type*} [Fintype G] (f : G → ℝ) : ℝ :=
  ∑ x, |f x|

noncomputable def sumset {G : Type*} [AddCommGroup G] [DecidableEq G] (S T : Finset G) : Finset G :=
  S.biUnion fun x => T.image fun y => x + y

def ctrl {G H : Type*} (ev : H → G → ℂ) (S : Finset G) (Γ : Finset H) (ε : ℝ) : Prop :=
  ∀ x ∈ S, ∀ γ ∈ Γ, ‖(1 : ℂ) - ev γ x‖ ≤ ε

noncomputable def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : Type) [Fintype H] [DecidableEq H] (ev : H → G → ℂ)
    (B B' A : Finset G) (hAB : A ⊆ B)
    (f : G → ℝ)
    (hfB' : ∀ x ∉ B', f x = 0)
    (hfrange : ∀ x ∈ B', -1 ≤ f x ∧ f x ≤ 1)
    (α τ ν : ℝ)
    (hα : α = (A.card : ℝ) / (B.card : ℝ))
    (hτ : τ = l1real f / (B.card : ℝ))
    (hsum : (∑ γ : H, ‖fourier ev (fun x => (f x : ℂ)) γ‖ *
        ‖fourier ev (fun x => (if x ∈ A then (1 : ℂ) else 0) - (α : ℂ) * (if x ∈ B then (1 : ℂ) else 0)) γ‖ ^ 2)
      = ν * α * l1real f * (A.card : ℝ) * (Fintype.card G : ℝ)),
    ∃ Λ : Finset H, ∃ d : ℕ, d = Λ.card ∧
      (d : ℝ) ≤ (2 : ℝ) ^ 16 * Lsh τ * (ν * α)⁻¹ ∧
      ∀ B'' : Finset G,
        (∀ x : G, x ∈ B'' ↔ -x ∈ B'') →
        ctrl ev B'' Λ ((4 * (d : ℝ))⁻¹) →
        (((sumset (sumset B'' B'') B) \ B).card : ℝ) ≤ ((2 : ℝ) ^ 17)⁻¹ * ν * α * (B.card : ℝ) →
        (((sumset B'' B') \ B').card : ℝ) ≤ ((2 : ℝ) ^ 4)⁻¹ *
          Real.exp (-(16 * Lsh τ * Lsh (ν * α))) * (B'.card : ℝ) →
        ∃ x : G, (1 + ((2 : ℝ) ^ 16)⁻¹ * ν) * α * (B''.card : ℝ) ≤
          (((A.image fun a => a - x) ∩ B'').card : ℝ)

end Audit.A3491s7
